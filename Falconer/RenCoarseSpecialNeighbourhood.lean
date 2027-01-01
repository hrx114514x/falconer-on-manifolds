import Falconer.RenCoarseTubeEnergyMean
import Falconer.RenProjectionPairTrim

namespace Falconer
noncomputable section
open Classical Set Metric
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Exact variable-degree averaging selects one retained original
coarse tube with many original point-cell neighbors. -/
theorem ren_coarse_special_neighbourhood
    (P P' : Finset (Fin d→ℤ)) (T : Finset (RenGraphNetTube d))
    (G G' : (Fin d→ℤ)→Finset (RenGraphNetTube d))
    (D : ℕ) (hD : 0<D) (hP : P.Nonempty)
    (hsub : P'⊆P) (hsize : (P.card:ℝ)≤2*P'.card)
    (δ s Λ : ℝ) (hδ : 0<δ) (o : Fin d→ℝ)
    (hG : ∀ p∈P',G' p⊆G p ∧ G' p⊆T ∧ (D:ℝ)≤4*(G' p).card ∧
      ∀ u∈G' p,renCoarseTubePointEnergy δ s o P G u≤Λ) :
    ∃ u∈T,∃ Q : Finset (Fin d→ℤ),Q.Nonempty ∧ Q⊆P' ∧
      (D:ℝ)*P.card≤8*T.card*Q.card ∧
      (∀ p∈Q,u∈G' p) ∧
      (∑ p∈Q,∑ z∈Q,(max δ (renGraphPairDistance o δ p z))^(-s))≤Λ := by
  have hP0 : 0<(P.card:ℝ) := by exact_mod_cast hP.card_pos
  have hD0 : 0<(D:ℝ) := by exact_mod_cast hD
  have hP' : P'.Nonempty := Finset.card_pos.mp (by
    by_contra! h
    have hh := Nat.le_zero.mp h
    rw [hh,Nat.cast_zero,mul_zero] at hsize
    linarith)
  obtain ⟨p,hp⟩ := hP'
  have hG' : (G' p).Nonempty := Finset.card_pos.mp (by
    by_contra! h
    have hh := Nat.le_zero.mp h
    have hd := (hG p hp).2.2.1
    rw [hh,Nat.cast_zero,mul_zero] at hd
    linarith)
  have hT := hG'.mono (hG p hp).2.1
  let Q := fun u : RenGraphNetTube d=>P'.filter fun p=>u∈G' p
  let f := fun u : RenGraphNetTube d=>((Q u).card:ℝ)
  obtain ⟨u,hu,hmax⟩ := Finset.exists_max_image T f hT
  have hsum : (D:ℝ)*P'.card≤4*∑ u∈T,f u := by
    have he : ∑ u∈T,f u=∑ p∈P',((G' p).card:ℝ) := by
      dsimp [f,Q]
      calc
        _ = ∑ u∈T,∑ p∈P',if u∈G' p then (1:ℝ) else 0 := by simp [Finset.sum_filter]
        _ = ∑ p∈P',∑ u∈T,if u∈G' p then (1:ℝ) else 0 := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [←Finset.sum_filter]
          have he : T.filter (fun u=>u∈G' p)=G' p := by
            ext u
            simp only [Finset.mem_filter]
            exact ⟨And.right,fun hv=>⟨(hG p hp).2.1 hv,hv⟩⟩
          rw [he]
          simp
    rw [he,Finset.mul_sum]
    calc
      _ = ∑ _p∈P',(D:ℝ) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun p hp=>(hG p hp).2.2.1
  have hmaxsum : ∑ v∈T,f v≤T.card*f u := by
    calc
      _ ≤ ∑ _v∈T,f u := Finset.sum_le_sum hmax
      _ = _ := by simp
  have hbound : (D:ℝ)*P.card≤8*T.card*(Q u).card := by
    calc
      _ ≤ (D:ℝ)*(2*(P'.card:ℝ)) := mul_le_mul_of_nonneg_left hsize hD0.le
      _ = 2*((D:ℝ)*P'.card) := by ring
      _ ≤ 2*(4*(∑ v∈T,f v)) := mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ ≤ 2*(4*(T.card*f u)) := by gcongr
      _ = _ := by dsimp [f]; ring
  have hQc : 0<(Q u).card := by
    by_contra! h
    have hh := Nat.le_zero.mp h
    rw [hh,Nat.cast_zero,mul_zero] at hbound
    exact (not_lt_of_ge hbound) (mul_pos hD0 hP0)
  have hQ : (Q u).Nonempty := Finset.card_pos.mp hQc
  obtain ⟨p,hp⟩ := hQ
  have hp' := (Finset.mem_filter.mp hp).1
  have hPu := (Finset.mem_filter.mp hp).2
  have hE := (hG p hp').2.2.2 u hPu
  have hQsub : Q u⊆P.filter (fun p=>u∈G p) := by
    intro z hz
    obtain ⟨hz',hu'⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hsub hz',(hG z hz').1 hu'⟩
  refine ⟨u,hu,Q u,⟨p,hp⟩,Finset.filter_subset _ _,hbound,fun z hz=>(Finset.mem_filter.mp hz).2,?_⟩
  apply le_trans _ hE
  unfold renCoarseTubePointEnergy
  have hn (p z : Fin d→ℤ) : 0≤(max δ (renGraphPairDistance o δ p z))^(-s) :=
    Real.rpow_nonneg (hδ.le.trans (le_max_left _ _)) _
  calc
    _ ≤ ∑ p∈Q u,∑ z∈P.filter (fun p=>u∈G p),(max δ (renGraphPairDistance o δ p z))^(-s) :=
      Finset.sum_le_sum fun p _=>Finset.sum_le_sum_of_subset_of_nonneg hQsub (fun z _ _=>hn p z)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hQsub (fun p _ _=>Finset.sum_nonneg fun z _=>hn p z)

end
end Falconer
