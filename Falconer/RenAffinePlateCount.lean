import Falconer.RenAffinePlateGeometry

/-! Actual affine-band neighbour counts on one fixed finite incidence
graph, with the whole original tube family as the nonconcentration
input. -/
namespace Falconer
noncomputable section
open Set Finset

variable {d : ℕ} {α β W : Type*} [DecidableEq α] [DecidableEq β]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def renPlateNeighbours (P : Finset α) (E : Finset (α × β))
    (t : β) (x : α → EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] W) (h : EuclideanSpace ℝ (Fin d))
    (r : ℝ) : Finset α := by
  classical
  exact P.filter fun p => (p,t)∈E ∧ ‖L (x p-h)‖ ≤ r

def renPlateTubeInside (b v : EuclideanSpace ℝ (Fin d)) (e : ℝ)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] W) (h : EuclideanSpace ℝ (Fin d))
    (w : ℝ) : Prop :=
  ∀ y : EuclideanSpace ℝ (Fin d), (∃ t : ℝ, |t| ≤ 1 ∧ ‖y-(b+t • v)‖ ≤ e) →
    ‖L (y-h)‖ ≤ w

theorem renPlateTubeInside_mono (b v : EuclideanSpace ℝ (Fin d)) (e : ℝ)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] W) (h : EuclideanSpace ℝ (Fin d)) :
    Monotone (renPlateTubeInside b v e L h) := by
  intro r s hrs hr y hy
  exact (hr y hy).trans hrs

def renPlateCellConstant (d H : ℕ) : ℝ :=
  ((2*(H+1)+7:ℕ):ℝ)^d*(4*(H:ℝ)+6)

theorem renPlate_neighbours_inside {δ r : ℝ} (H : ℕ)
    (P : Finset α) (E : Finset (α × β)) (t : β)
    (x : α → EuclideanSpace ℝ (Fin d))
    (b v h : EuclideanSpace ℝ (Fin d)) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] W)
    (hL : ‖L‖ ≤ 1)
    (hInc : ∀ p∈P, (p,t)∈E → ∃ s : ℝ, |s| ≤ 1 ∧ ‖x p-(b+s • v)‖ ≤ (H:ℝ)*δ)
    (hactive : (renPlateNeighbours P E t x L h r).Nonempty) :
    renPlateTubeInside b v ((H:ℝ)*δ) L h (r+2*(H:ℝ)*δ+2*‖L v‖) := by
  classical
  obtain ⟨p,hp⟩ := hactive
  obtain ⟨hp',he,hband⟩ := Finset.mem_filter.mp hp
  obtain ⟨s,hs,hnear⟩ := hInc p hp' he
  intro y hy
  obtain ⟨u,hu,hynear⟩ := hy
  have ht := renPlate_wholeTubeBand L hL h b v (x p) y s u r ((H:ℝ)*δ) hs hu hband hnear hynear
  convert ht using 1 <;> ring

/-- Each tube has O(δ^-1) neighbours, and if its direction has positive
normal length a, at most O(δ^-1 r/a). Both use the same original E
and an injective actual occupied-address map on P. -/
theorem renPlate_neighbours_count {δ r : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hrδ : δ≤r)
    (H : ℕ) (P : Finset α) (E : Finset (α × β)) (t : β)
    (x : α → EuclideanSpace ℝ (Fin d))
    (hinj : Set.InjOn (fun p => renBSGAddr δ (fun i => x p i)) (↑P:Set α))
    (b v h : EuclideanSpace ℝ (Fin d)) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] W)
    (hL : ‖L‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hInc : ∀ p∈P, (p,t)∈E → ∃ s : ℝ, |s| ≤ 1 ∧ ‖x p-(b+s • v)‖ ≤ (H:ℝ)*δ) :
    let a := ‖L v‖
    let Q := renPlateNeighbours P E t x L h r
    (Q.card:ℝ) ≤ renPlateCellConstant d H / δ ∧
      (0 < a → (Q.card:ℝ) ≤ renPlateCellConstant d H * (r/a) / δ) := by
  classical
  let a := ‖L v‖
  let Q := renPlateNeighbours P E t x L h r
  let K : ℝ := ((2*(H+1)+7:ℕ):ℝ)^d
  have hK : 0 ≤ K := by positivity
  have hQ : Q ⊆ P := Finset.filter_subset _ _
  have hband (p : α) (hp : p∈Q) : ‖L (x p-h)‖ ≤ r := (Finset.mem_filter.mp hp).2.2
  have hW : ∀ p : α, ∃ s : ℝ, p∈Q → |s| ≤ 1 ∧ ‖x p-(b+s • v)‖ ≤ (H:ℝ)*δ := by
    intro p
    by_cases hp : p∈Q
    · obtain ⟨s,hs,hnear⟩ := hInc p (hQ hp) (Finset.mem_filter.mp hp).2.1
      exact ⟨s,fun _ => ⟨hs,hnear⟩⟩
    · exact ⟨0,fun hh => (hp hh).elim⟩
  choose s hs using hW
  have hlow := renPlate_intervalCells hδ Q x (hinj.mono hQ) b v hv H s (-1) 1 (by norm_num)
    (fun p hp => abs_le.mp (hs p hp).1) (fun p hp => (hs p hp).2)
  change (Q.card:ℝ) ≤ K*((1-(-1))/δ+2) at hlow
  change (Q.card:ℝ) ≤ _ ∧ (0<a → (Q.card:ℝ) ≤ _)
  constructor
  · apply hlow.trans
    rw [renPlateCellConstant]
    change K*((1-(-1))/δ+2) ≤ K*(4*(H:ℝ)+6)/δ
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hK
    apply (le_div_iff₀ hδ).mpr
    rw [add_mul,div_mul_cancel₀ _ hδ.ne']
    nlinarith [Nat.cast_nonneg (α:=ℝ) H]
  · intro ha
    by_cases hnon : Q.Nonempty
    · obtain ⟨p₀,hp₀⟩ := hnon
      let l := s p₀ - 2*(r+(H:ℝ)*δ)/a
      let u := s p₀ + 2*(r+(H:ℝ)*δ)/a
      have hr : 0 ≤ r := hδ.le.trans hrδ
      have hR : 0 ≤ 2*(r+(H:ℝ)*δ)/a := by positivity
      have hlu : l≤u := by dsimp [l,u]; linarith
      have hint : ∀ p∈Q, l≤s p ∧ s p≤u := by
        intro p hp
        have hgap := renPlate_parameter_gap L hL h b v (x p₀) (x p)
          (s p₀) (s p) r ((H:ℝ)*δ) (hband p₀ hp₀) (hband p hp)
          (hs p₀ hp₀).2 (hs p hp).2
        have hh := (le_div_iff₀ ha).mpr hgap
        obtain ⟨hh₁,hh₂⟩ := abs_le.mp hh
        dsimp [l,u]
        constructor <;> linarith
      have hcard := renPlate_intervalCells hδ Q x (hinj.mono hQ) b v hv H s l u hlu hint
        (fun p hp => (hs p hp).2)
      change (Q.card:ℝ) ≤ K*((u-l)/δ+2) at hcard
      have ha1 : a≤1 := (renPlate_normal_contract L hL v).trans hv
      have hra : δ ≤ r/a := (le_div_iff₀ ha).mpr (by nlinarith)
      have hnum : r+(H:ℝ)*δ ≤ (1+(H:ℝ))*r := by nlinarith [Nat.cast_nonneg (α:=ℝ) H]
      apply hcard.trans
      rw [renPlateCellConstant]
      change K*((u-l)/δ+2) ≤ (K*(4*(H:ℝ)+6))*(r/a)/δ
      rw [mul_assoc,mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ hK
      apply (le_div_iff₀ hδ).mpr
      rw [add_mul,div_mul_cancel₀ _ hδ.ne']
      dsimp [l,u]
      have hdiv := div_le_div_of_nonneg_right hnum ha.le
      have hdiv' : 4*(r+(H:ℝ)*δ)/a ≤ 4*(1+(H:ℝ))*(r/a) := by
        calc
          _ = 4*((r+(H:ℝ)*δ)/a) := by ring
          _ ≤ 4*(((1+(H:ℝ))*r)/a) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
          _ = _ := by ring
      have he : s p₀+2*(r+(H:ℝ)*δ)/a-(s p₀-2*(r+(H:ℝ)*δ)/a) =
          4*(r+(H:ℝ)*δ)/a := by ring
      rw [he]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hnon,Finset.card_empty,Nat.cast_zero]
      exact div_nonneg (mul_nonneg (by unfold renPlateCellConstant; positivity) (div_nonneg (hδ.le.trans hrδ) ha.le)) hδ.le

end
end Falconer
