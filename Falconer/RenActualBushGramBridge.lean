import Falconer.RenActualBushKakeya
import Falconer.RenBushAxisWitness
import Falconer.RenKakeyaGram

/-! Exact bridge from greedy affine avoidance of actual occupied-cell
centers through the graph-rounded physical unit tube to the multilinear
wedge weight. This joins the finite selection and volume arguments
without an independent assumption of transverse tube directions. -/
namespace Falconer
noncomputable section
open Classical Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace BigOperators

variable {d m : ℕ}

def renBushPhysicalCenter (b : OrthonormalBasis (Fin d) ℝ (RenKakeyaSpace d))
    (o : Fin d → ℝ) (δ : ℝ) (z : Fin d → ℤ) : RenKakeyaSpace d :=
  renGraphLift b (RenGraphNetTube.gridPoint o δ z)

/-- The actual rounded graph tube through two occupied cell centers
has a Gram-stable signed unit-axis witness. The only transversality
premise is the greedy affine avoidance of the chosen original centers. -/
theorem renBushGraph_wedge_of_actual_hits
    (b : OrthonormalBasis (Fin d) ℝ (RenKakeyaSpace d)) (o : Fin d → ℝ)
    (p : Fin d → ℤ) (q : Fin m → Fin d → ℤ) (f : Fin m → RenGraphNetTube d)
    {δ C ρ B : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hρ : 0 < ρ) (hB : 0 < B)
    (hsize : ∀ i, ‖renBushPhysicalCenter b o δ (q i)-renBushPhysicalCenter b o δ p‖ ≤ B)
    (havoid : ∀ i, ∀ u ∈ Submodule.span ℝ
      ((fun j => renBushPhysicalCenter b o δ (q j)-renBushPhysicalCenter b o δ p) '' Set.Iio i),
      ρ ≤ ‖renBushPhysicalCenter b o δ (q i)-renBushPhysicalCenter b o δ p-u‖)
    (hHit₀ : ∀ i, (f i).hit δ (C*δ) (RenGraphNetTube.gridPoint o δ p))
    (hHit₁ : ∀ i, (f i).hit δ (C*δ) (RenGraphNetTube.gridPoint o δ (q i)))
    (hsmall : (m.factorial:ℝ)*(m:ℝ)*(2*(8*(d:ℝ)*C*δ/ρ)) ≤ (ρ/B)^(2*m)/2) :
    ENNReal.ofReal ((ρ/B)^m/2) ≤ renKakeyaWedge (fun i => (f i).physicalAxis b δ) := by
  let center := renBushPhysicalCenter b o δ
  let p₀ := center p
  let x := fun i => center (q i)
  let v := fun i => x i-p₀
  let w := fun i => (f i).physicalAxis b δ
  let a := fun i => (f i).physicalAnchor b δ
  let e := 2*(d:ℝ)*(C*δ)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hunit (i : Fin m) : ‖w i‖ = 1 := RenGraphNetTube.physicalAxis_unit b δ (f i)
  have hbase (i : Fin m) : p₀ ∈ renAnchorTube (w i) (a i) e :=
    RenGraphNetTube.physical_hit b δ (C*δ) (by positivity) (f i) _ (hHit₀ i)
  have hpoint (i : Fin m) : x i ∈ renAnchorTube (w i) (a i) e :=
    RenGraphNetTube.physical_hit b δ (C*δ) (by positivity) (f i) _ (hHit₁ i)
  have hfar (i : Fin m) : ρ ≤ ‖v i‖ := by
    simpa [v,x,p₀,center] using havoid i 0 (Submodule.zero_mem _)
  have hNear (i : Fin m) : ∃ s : ℝ, (s=1 ∨ s=-1) ∧
      ‖renUnit (v i)-s • w i‖ ≤ 8*(d:ℝ)*C*δ/ρ := by
    obtain ⟨t₀,ht₀⟩ := (renAnchorTube_iff_physical (w i) (a i) p₀ e (hunit i)).mp (hbase i)
    obtain ⟨t₁,ht₁⟩ := (renAnchorTube_iff_physical (w i) (a i) (x i) e (hunit i)).mp (hpoint i)
    obtain ⟨s,hs,herr⟩ := renTube_unit_axis_witness p₀ (x i) (a i) (w i)
      t₀ t₁ e ρ (hunit i) he hρ (hfar i) ht₀ ht₁
    refine ⟨s,hs,herr.trans_eq ?_⟩
    dsimp [e]
    ring
  choose s hs herr using hNear
  have hw (i : Fin m) : ‖s i • w i‖ ≤ 1 := by
    rcases hs i with h|h <;> simp [h,hunit i]
  have H := renKakeyaWedge_stable_lower v (fun i => s i • w i) ρ B
    (8*(d:ℝ)*C*δ/ρ) hρ hB (by positivity) hsize havoid hw herr hsmall
  rw [renKakeyaWedge_signed w s hs] at H
  exact H

/-- Actual frozen secondary tuple count. The transverse wedge is
derived from the actual affine avoidance of these occupied centers
and their assigned tube incidences, before invoking the separately
stated deep CV upper bound. -/
theorem renBushGraphKakeya_frozen_degree_from_avoidance
    (b : OrthonormalBasis (Fin d) ℝ (RenKakeyaSpace d))
    (o : Fin d → ℝ) (P₀ : Finset (Fin d → ℤ))
    (S : Finset (RenGraphNetTube d))
    (E : Finset ((Fin d → ℤ) × RenGraphNetTube d)) (q : Fin m → Fin d → ℤ)
    {δ C M ρ B : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hρ : 0 < ρ) (hB : 0 < B) (hm : 2 ≤ m) (hd : 0 < d)
    (K : ℝ≥0∞) (hCV : renCarberyValdimarssonBound d m K)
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
    (P₀.card:ℝ≥0∞)*(ENNReal.ofReal ((ρ/B)^m/2))^(renKakeyaExponent m) ≤
      K*ENNReal.ofReal (2*(d:ℝ)*(C+1))^d*
        (ENNReal.ofReal M^(renKakeyaExponent m))^m := by
  apply renBushGraphKakeya_frozen_degree b o P₀ S E q hδ hC hm hd _ K hCV hHit₀ _ hDegree
  intro p hp
  obtain ⟨f,hf⟩ := hWitness p hp
  refine ⟨f,hf,?_⟩
  exact renBushGraph_wedge_of_actual_hits b o p q f hδ hC hρ hB
    (hsize p hp) (havoid p hp)
    (fun i => hHit₀ p hp (f i) (hf i).1 (hf i).2.1)
    (fun i => hHit₁ i (f i) (hf i).1 (hf i).2.2) hsmall

end
end Falconer
