import Falconer.RenActualBushGraphFreeze
import Falconer.RenGramVolume

namespace Falconer
noncomputable section
open Set MeasureTheory Metric Finset
open scoped ENNReal RealInnerProductSpace BigOperators
open Classical
set_option maxHeartbeats 2000000
variable {d m : ℕ}

/-- The nonendpoint counting estimate needed by the actual frozen graph.
Radius is Wδ, with W fixed before δ→0. -/
def renWeakCVGraphBound (d m : ℕ) (W η K : ℝ) : Prop :=
  ∀ (P : Finset (RenKakeyaSpace d)) (T : Fin m → Finset (RenGraphNetTube d))
    (a v : RenGraphNetTube d → RenKakeyaSpace d) (δ γ : ℝ),
    0 < δ → δ ≤ 1 → 0 < γ → γ ≤ 1 →
    (∀ t, ‖v t‖=1) →
    (∀ p ∈ P, ‖p‖≤1) →
    (∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → δ ≤ dist p p') →
    (∀ p ∈ P, ∃ f : Fin m → RenGraphNetTube d,
      (∀ i, f i ∈ T i ∧ ‖renPerpendicular (v (f i)) (p-a (f i))‖≤W*δ) ∧
      γ ≤ (renGram (fun i => v (f i))).det) →
    (P.card:ℝ) ≤ K*γ^(-((d*(m+1):ℕ):ℝ))*δ^(-η)*
      ∏ i, ((T i).card:ℝ)^(renKakeyaExponent m)

/-- Exact lattice separation in the original physical orthonormal lift. -/
theorem renBushGraph_center_separated
    (b : OrthonormalBasis (Fin d) ℝ (RenKakeyaSpace d))
    (o : Fin d → ℝ) {δ : ℝ} (hδ : 0 < δ)
    {p q : Fin d → ℤ} (hpq : p≠q) :
    δ ≤ dist (renBushPhysicalCenter b o δ p) (renBushPhysicalCenter b o δ q) := by
  have hne : ∃ j, p j ≠ q j := by
    by_contra! H
    exact hpq (funext H)
  obtain ⟨j,hj⟩ := hne
  have hInt : (1:ℝ) ≤ |(p j:ℝ)-(q j:ℝ)| := by
    have H : (1:ℤ) ≤ |p j-q j| := by
      have hpos := abs_pos.mpr (show p j-q j≠0 by omega)
      omega
    exact_mod_cast H
  have H := abs_real_inner_le_norm (b j) (renBushPhysicalCenter b o δ p-renBushPhysicalCenter b o δ q)
  rw [b.norm_eq_one,one_mul,← b.repr_apply_apply,map_sub] at H
  change |b.repr (renBushPhysicalCenter b o δ p) j-b.repr (renBushPhysicalCenter b o δ q) j| ≤ _ at H
  rw [renBushPhysicalCenter,renBushPhysicalCenter,renGraphLift_coord,renGraphLift_coord] at H
  have he : RenGraphNetTube.gridPoint o δ p j-RenGraphNetTube.gridPoint o δ q j =
      δ*((p j:ℝ)-(q j:ℝ)) := by simp [RenGraphNetTube.gridPoint]; ring
  rw [he,abs_mul,abs_of_pos hδ] at H
  rw [dist_eq_norm]
  exact (by simpa using mul_le_mul_of_nonneg_left hInt hδ.le : δ ≤ _).trans H

/-- Apply the weaker point counting theorem to the actual frozen
tuple, using the identical original two-edge witnesses. -/
theorem renBushGraph_weak_frozen_degree
    (b : OrthonormalBasis (Fin d) ℝ (RenKakeyaSpace d))
    (o : Fin d → ℝ) (P₀ : Finset (Fin d → ℤ))
    (S : Finset (RenGraphNetTube d))
    (E : Finset ((Fin d → ℤ) × RenGraphNetTube d)) (q : Fin m → Fin d → ℤ)
    {δ C M ρ B η K : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : 0 ≤ C)
    (hρ : 0 < ρ) (hρB : ρ ≤ B) (hB : 0 < B) (hm : 2 ≤ m) (hd : 0 < d)
    (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hWeak : renWeakCVGraphBound d m (2*(d:ℝ)*(C+1)) η K)
    (hbound : ∀ p ∈ P₀, ‖renBushPhysicalCenter b o δ p‖ ≤ 1)
    (hHit₀ : ∀ p ∈ P₀, ∀ t ∈ S, (p,t) ∈ E →
      t.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p))
    (hHit₁ : ∀ i, ∀ t ∈ S, (q i,t) ∈ E →
      t.hit δ (C*δ) (RenGraphNetTube.gridPoint o δ (q i)))
    (hWitness : ∀ p ∈ P₀, ∃ f : Fin m → RenGraphNetTube d,
      ∀ i, f i ∈ S ∧ (p,f i) ∈ E ∧ (q i,f i) ∈ E)
    (hsize : ∀ p ∈ P₀, ∀ i, ‖renBushPhysicalCenter b o δ (q i)-renBushPhysicalCenter b o δ p‖ ≤ B)
    (havoid : ∀ p ∈ P₀, ∀ i, ∀ u ∈ Submodule.span ℝ
      ((fun j => renBushPhysicalCenter b o δ (q j)-renBushPhysicalCenter b o δ p) '' Set.Iio i),
      ρ ≤ ‖renBushPhysicalCenter b o δ (q i)-renBushPhysicalCenter b o δ p-u‖)
    (hsmall : (m.factorial:ℝ)*(m:ℝ)*(2*(8*(d:ℝ)*C*δ/ρ)) ≤ (ρ/B)^(2*m)/2)
    (hDegree : ∀ i, ((RenGraphNetTube.pointBush S E (q i)).card:ℝ) ≤ M) :
    (P₀.card:ℝ) ≤ K*(((ρ/B)^m/2)^2)^(-((d*(m+1):ℕ):ℝ))*δ^(-η)*
      M^((m:ℝ)/((m:ℝ)-1)) := by
  let emb := renBushPhysicalEmbedding b o hδ
  let P := P₀.map emb
  let T := fun i => RenGraphNetTube.pointBush S E (q i)
  let a := fun t : RenGraphNetTube d => t.physicalAnchor b δ
  let v := fun t : RenGraphNetTube d => t.physicalAxis b δ
  let γ := ((ρ/B)^m/2)^2
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγ1 : γ ≤ 1 := by
    have H := pow_le_one₀ (show 0≤ρ/B by positivity) ((div_le_one hB).mpr hρB) (n:=m)
    dsimp [γ]
    exact pow_le_one₀ (by positivity) (by linarith)
  have hu (t) : ‖v t‖=1 := RenGraphNetTube.physicalAxis_unit b δ t
  have hp (p) (hp : p ∈ P) : ‖p‖≤1 := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hp
    exact hbound z hz
  have hs (p) (hp : p ∈ P) (p') (hp' : p' ∈ P) (hne : p≠p') : δ ≤ dist p p' := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨z',hz',rfl⟩ := Finset.mem_map.mp hp'
    exact renBushGraph_center_separated b o hδ (fun h => hne (congrArg emb h))
  have hw (p) (hp : p ∈ P) : ∃ f : Fin m → RenGraphNetTube d,
      (∀ i, f i ∈ T i ∧ ‖renPerpendicular (v (f i)) (p-a (f i))‖≤2*(d:ℝ)*(C+1)*δ) ∧
      γ ≤ (renGram (fun i => v (f i))).det := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨f,hf⟩ := hWitness z hz
    refine ⟨f,?_,?_⟩
    · intro i
      refine ⟨Finset.mem_filter.mpr ⟨(hf i).1,(hf i).2.2⟩,?_⟩
      have H := RenGraphNetTube.physical_hit b δ (C*δ) (by positivity) (f i) _
        (hHit₀ z hz (f i) (hf i).1 (hf i).2.1)
      apply le_trans H
      have H' : 0 ≤ 2*(d:ℝ)*δ := by positivity
      nlinarith
    · have H := renBushGraph_wedge_of_actual_hits b o z q f hδ hC hρ hB
        (hsize z hz) (havoid z hz)
        (fun i => hHit₀ z hz (f i) (hf i).1 (hf i).2.1)
        (fun i => hHit₁ i (f i) (hf i).1 (hf i).2.2) hsmall
      rw [renKakeyaWedge_eq_gram] at H
      have he := (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp H
      have hn : 0 ≤ (renGram (fun i => v (f i))).det := renGram_det_nonnegative _
      have H' := pow_le_pow_left₀ (show 0≤(ρ/B)^m/2 by positivity) he 2
      rw [Real.sq_sqrt hn] at H'
      exact H'
  have H := hWeak P T a v δ γ hδ hδ1 hγ hγ1 hu hp hs hw
  rw [show P.card=P₀.card by simp [P]] at H
  apply H.trans
  have he := (renKakeyaExponent_pos hm).le
  have hprod : (∏ i, ((T i).card:ℝ)^(renKakeyaExponent m)) ≤ M^((m:ℝ)/((m:ℝ)-1)) := by
    calc
      _ ≤ ∏ _i : Fin m, M^(renKakeyaExponent m) :=
        Finset.prod_le_prod (fun _ _ => Real.rpow_nonneg (by positivity) _)
          (fun i _ => Real.rpow_le_rpow (by positivity) (hDegree i) he)
      _ = _ := by
        simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.rpow_natCast,← Real.rpow_mul hM]
        congr 1
        unfold renKakeyaExponent
        ring
  exact mul_le_mul_of_nonneg_left hprod (by positivity)

end
end Falconer
