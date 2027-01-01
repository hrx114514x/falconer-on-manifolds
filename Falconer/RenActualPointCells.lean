import Falconer.RenActualBushPhysical
import Falconer.RenActualSeparated
import Falconer.RenFixedScale

/-! From the original finite point draw to exact occupied half-open
dyadic addresses, without losing a sampled label or counting repeated
labels as separate cells. The selected representative is an original
sample, while coarse tests are evaluated on physical cell corners. -/
namespace Falconer
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal

variable {d n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

def renSampleCellAddress (b : OrthonormalBasis (Fin d) ℝ E)
    (o : Fin d → ℝ) (δ : ℝ) (x : E) : Fin d → ℤ :=
  renBushAddress o δ (fun i => b.repr x i)

def renSampleCellCorner (b : OrthonormalBasis (Fin d) ℝ E)
    (o : Fin d → ℝ) (δ : ℝ) (p : Fin d → ℤ) : E :=
  renGraphLift b (RenGraphNetTube.gridPoint o δ p)

theorem renSampleCell_corner_near (b : OrthonormalBasis (Fin d) ℝ E)
    (o : Fin d → ℝ) {δ : ℝ} (hδ : 0<δ)
    (x : E) :
    dist x (renSampleCellCorner b o δ (renSampleCellAddress b o δ x)) ≤ (d:ℝ)*δ := by
  rw [dist_eq_norm]
  have hh := renBushAddress_near hδ o (fun i => b.repr x i)
  have h := renGraphLift_norm_bound b
    (RenGraphNetTube.gridPoint o δ (renBushAddress o δ (fun i => b.repr x i))-
      (fun i => b.repr x i))
  rw [renGraphLift_sub,renGraphLift_repr,norm_sub_rev] at h
  exact h.trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))

theorem renSampleCell_same_near (b : OrthonormalBasis (Fin d) ℝ E)
    (o : Fin d → ℝ) {δ : ℝ} (hδ : 0<δ) (x y : E)
    (he : renSampleCellAddress b o δ x=renSampleCellAddress b o δ y) :
    dist x y≤(d:ℝ)*δ := by
  rw [dist_eq_norm]
  have hh := renBushAddress_same_cell hδ o (fun i => b.repr x i) (fun i => b.repr y i) he
  have ht := renGraphLift_norm_bound b ((fun i => b.repr x i)-(fun i => b.repr y i))
  rw [renGraphLift_sub,renGraphLift_repr,renGraphLift_repr] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))

def renSampleCells (b : OrthonormalBasis (Fin d) ℝ E)
    (o : Fin d → ℝ) (δ : ℝ) (x : Fin n → E) : Finset (Fin d → ℤ) :=
  Finset.univ.image (fun j => renSampleCellAddress b o δ (x j))

/-- Original finite cell representatives, selected without moving
any point and with actual address equality. -/
theorem renSampleCells_reps (b : OrthonormalBasis (Fin d) ℝ E)
    (o : Fin d → ℝ) (δ : ℝ) (x : Fin n → E) :
    ∃ rep : (Fin d → ℤ) → E,
      ∀ p∈renSampleCells b o δ x, (∃ j, rep p=x j) ∧
        renSampleCellAddress b o δ (rep p)=p := by
  classical
  have h (p : Fin d → ℤ) (hp : p∈renSampleCells b o δ x) :=
    Finset.mem_image.mp hp
  let rep := fun p => if hp : p∈renSampleCells b o δ x then x (Classical.choose (h p hp)) else 0
  refine ⟨rep,?_⟩
  intro p hp
  have hh := Classical.choose_spec (h p hp)
  simp only [rep,dif_pos hp]
  exact ⟨⟨_,rfl⟩,hh.2⟩

/-- A point's fine dyadic cell fiber is charged only using actual
sample labels in a physical ball around the original representative. -/
theorem renSampleCells_card_lower (b : OrthonormalBasis (Fin d) ℝ E)
    (o : Fin d → ℝ) {δ u t C R : ℝ} (hδ : 0<δ) (hd : 0<d)
    (ht : 0≤t) (hC : 0≤C) (x : Fin n → E)
    (hx : ∀ i, x i∈closedBall (0:E) R)
    (hn : (n:ℝ)≤2*δ^(-t))
    (hball : ∀ v∈closedBall (0:E) R, ∀ r≥δ,
      (renSampleOccupancy (closedBall v r) x:ℝ)≤C*δ^(-4*u)*(n:ℝ)*r^t)
    (rep : (Fin d → ℤ) → E)
    (hrep : ∀ p∈renSampleCells b o δ x, (∃ j, rep p=x j) ∧
        renSampleCellAddress b o δ (rep p)=p) :
    (n:ℝ) ≤ (renSampleCells b o δ x).card*(2*C*(d:ℝ)^t*δ^(-4*u)) := by
  classical
  let f : Fin n → Fin d → ℤ := fun j => renSampleCellAddress b o δ (x j)
  let P := renSampleCells b o δ x
  have hdim : (1:ℝ)≤d := by exact_mod_cast (show 1≤d by omega)
  have hr : δ≤(d:ℝ)*δ := by nlinarith
  have hn' : (n:ℝ)*δ^t≤2 := by
    calc
      _ ≤ 2*δ^(-t)*δ^t := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hδ.le _)
      _ = _ := by rw [mul_assoc,← Real.rpow_add hδ,neg_add_cancel,Real.rpow_zero,mul_one]
  have hfib (p : Fin d → ℤ) (hp : p∈P) :
      ((Finset.univ.filter fun j : Fin n => f j=p).card:ℝ) ≤ 2*C*(d:ℝ)^t*δ^(-4*u) := by
    obtain ⟨⟨j,hj⟩,ha⟩ := hrep p hp
    have hsub : Finset.univ.filter (fun j : Fin n => f j=p) ⊆
        Finset.univ.filter (fun j : Fin n => x j∈closedBall (rep p) ((d:ℝ)*δ)) := by
      intro i hi
      have he := (Finset.mem_filter.mp hi).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,mem_closedBall.mpr ?_⟩
      exact renSampleCell_same_near b o hδ (x i) (rep p) (he.trans ha.symm)
    have hh : ((Finset.univ.filter fun j : Fin n => f j=p).card:ℝ) ≤
        renSampleOccupancy (closedBall (rep p) ((d:ℝ)*δ)) x := by
      rw [renSampleOccupancy_filter]
      exact_mod_cast Finset.card_le_card hsub
    calc
      _ ≤ _ := hh
      _ ≤ C*δ^(-4*u)*(n:ℝ)*(((d:ℝ)*δ)^t) := hball _ (hj.symm ▸ hx j) _ hr
      _ = C*(d:ℝ)^t*δ^(-4*u)*((n:ℝ)*δ^t) := by
        rw [Real.mul_rpow (Nat.cast_nonneg _) hδ.le]; ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hn' (show 0≤C*(d:ℝ)^t*δ^(-4*u) by positivity)
        convert hh using 1 <;> ring
  simpa [P,renSampleCells,f] using ren_card_le_image_mul (Finset.univ:Finset (Fin n)) f _ hfib

def renSampleCells_ball (b : OrthonormalBasis (Fin d) ℝ E)
    (o : Fin d → ℝ) (δ : ℝ) (x : Fin n → E) (z : E) (r : ℝ) : Finset (Fin d → ℤ) := by
  classical
  exact (renSampleCells b o δ x).filter
    fun p => renSampleCellCorner b o δ p∈closedBall z r

/-- Actual cell-corner ball nonconcentration at all radii ≥ δ. The
test may be centered anywhere: recenter on one selected original
point in the first hit cell and enlarge by the fixed dimension. -/
theorem renSampleCells_relative (b : OrthonormalBasis (Fin d) ℝ E)
    (o : Fin d → ℝ) {δ u t C R : ℝ} (hδ : 0<δ) (hd : 0<d)
    (ht : 0≤t) (hC : 0≤C) (x : Fin n → E)
    (hx : ∀ i, x i∈closedBall (0:E) R)
    (hn : (n:ℝ)≤2*δ^(-t))
    (hball : ∀ v∈closedBall (0:E) R, ∀ r≥δ,
      (renSampleOccupancy (closedBall v r) x:ℝ)≤C*δ^(-4*u)*(n:ℝ)*r^t)
    (rep : (Fin d → ℤ) → E)
    (hrep : ∀ p∈renSampleCells b o δ x, (∃ j, rep p=x j) ∧
        renSampleCellAddress b o δ (rep p)=p)
    (z : E) (r : ℝ) (hr : δ≤r) :
    ((renSampleCells_ball b o δ x z r).card:ℝ)≤
      2*C^2*(d:ℝ)^t*(2+2*(d:ℝ))^t*δ^(-8*u)*(renSampleCells b o δ x).card*r^t := by
  classical
  let P := renSampleCells b o δ x
  let S := renSampleCells_ball b o δ x z r
  have hS : S⊆P := Finset.filter_subset _ _
  have hRepInj : Set.InjOn rep (↑P:Set (Fin d → ℤ)) := by
    intro p hp q hq he
    rw [← (hrep p hp).2,← (hrep q hq).2,he]
  have hrepNear (p) (hp : p∈P) : dist (rep p) (renSampleCellCorner b o δ p) ≤ (d:ℝ)*δ := by
    have h := renSampleCell_corner_near b o hδ (rep p)
    rw [(hrep p hp).2] at h
    exact h
  have hr0 : 0<r := hδ.trans_le hr
  have hdim : (1:ℝ)≤d := by exact_mod_cast (show 1≤d by omega)
  have hrr : δ≤(2+2*(d:ℝ))*r := by nlinarith
  let B : ℝ := (2+2*(d:ℝ))*r
  by_cases hne : S.Nonempty
  · obtain ⟨p₀,hp₀⟩ := hne
    have hp₀P := hS hp₀
    have hp₀z := mem_closedBall.mp (Finset.mem_filter.mp hp₀).2
    obtain ⟨j,hj⟩ := (hrep p₀ hp₀P).1
    have hp₀R : rep p₀∈closedBall (0:E) R := hj.symm ▸ hx j
    have hclose (p) (hp : p∈S) : dist (rep p) (rep p₀)≤B := by
      have hpz := mem_closedBall.mp (Finset.mem_filter.mp hp).2
      have htri₁ := dist_triangle (rep p) (renSampleCellCorner b o δ p) (rep p₀)
      have htri₂ := dist_triangle (renSampleCellCorner b o δ p) z (rep p₀)
      have htri₃ := dist_triangle z (renSampleCellCorner b o δ p₀) (rep p₀)
      rw [dist_comm z (renSampleCellCorner b o δ p₀),
        dist_comm (renSampleCellCorner b o δ p₀) (rep p₀)] at htri₃
      dsimp [B]
      nlinarith [hrepNear p (hS hp),hrepNear p₀ hp₀P]
    have hF : (S.image rep).card=S.card := Finset.card_image_iff.mpr (hRepInj.mono hS)
    have hFc : (S.image rep).filter (fun y => y∈closedBall (rep p₀) B)=S.image rep := by
      apply Finset.filter_true_of_mem
      intro y hy
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
      exact mem_closedBall.mpr (hclose p hp)
    have hcount := ren_actual_sample_count x (S.image rep)
      (fun y hy => by obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy; obtain ⟨i,hi⟩ := (hrep p (hS hp)).1; exact ⟨i,hi.symm⟩)
      (closedBall (rep p₀) B)
    rw [hFc,hF] at hcount
    have hlow := renSampleCells_card_lower b o hδ hd ht hC x hx hn hball rep hrep
    change (n:ℝ)≤P.card*(2*C*(d:ℝ)^t*δ^(-4*u)) at hlow
    change (S.card:ℝ)≤_
    calc
      _ ≤ C*δ^(-4*u)*(n:ℝ)*B^t :=
        (by exact_mod_cast hcount : (S.card:ℝ)≤renSampleOccupancy (closedBall (rep p₀) B) x).trans
          (hball _ hp₀R _ hrr)
      _ ≤ C*δ^(-4*u)*(P.card*(2*C*(d:ℝ)^t*δ^(-4*u)))*B^t := by
        gcongr
      _ = _ := by
        dsimp [B,P]
        rw [Real.mul_rpow (by positivity : 0≤2+2*(d:ℝ)) hr0.le,
          show -8*u = -4*u+(-4*u) by ring, Real.rpow_add hδ]
        ring
  · change (S.card:ℝ)≤_
    rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.card_empty,Nat.cast_zero]
    positivity

end
end Falconer
