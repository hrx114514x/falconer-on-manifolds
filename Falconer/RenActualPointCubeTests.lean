import Falconer.RenActualPointCells

/-! Convert the verified physical corner-ball nonconcentration into
Ren's actual occupied-cell tests for arbitrary balls and half-open
coordinate cubes. No boundary identifications are introduced. -/
namespace Falconer
noncomputable section
open Classical Set Metric

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

def renPhysicalCell (b : OrthonormalBasis (Fin d) ℝ E)
    (o : Fin d → ℝ) (δ : ℝ) (p : Fin d → ℤ) : Set E :=
  {x | renSampleCellAddress b o δ x=p}

/-- Exact iff characterization by half-open coordinate inequalities,
including negative addresses and cell boundaries. -/
theorem renPhysicalCell_iff (b : OrthonormalBasis (Fin d) ℝ E)
    (o : Fin d → ℝ) {δ : ℝ} (hδ : 0<δ) (p : Fin d → ℤ) (x : E) :
    x∈renPhysicalCell b o δ p ↔ ∀ i,
      RenGraphNetTube.gridPoint o δ p i≤b.repr x i ∧
      b.repr x i<RenGraphNetTube.gridPoint o δ p i+δ := by
  constructor
  · intro hx i
    have h := renBushAddress_coordinate hδ o (fun j => b.repr x j) i
    change renSampleCellAddress b o δ x=p at hx
    unfold renSampleCellAddress at hx
    rwa [hx] at h
  · intro hx
    change renBushAddress o δ (fun j => b.repr x j)=p
    funext i
    apply Int.floor_eq_iff.mpr
    obtain ⟨hl,hu⟩ := hx i
    unfold RenGraphNetTube.gridPoint at hl hu
    refine ⟨(le_div_iff₀ hδ).mpr ?_,(div_lt_iff₀ hδ).mpr ?_⟩ <;> linarith

theorem renPhysicalCell_corner_near (b : OrthonormalBasis (Fin d) ℝ E)
    (o : Fin d → ℝ) {δ : ℝ} (hδ : 0<δ) (p : Fin d → ℤ)
    (x : E) (hx : x∈renPhysicalCell b o δ p) :
    dist x (renSampleCellCorner b o δ p)≤(d:ℝ)*δ := by
  have h := renSampleCell_corner_near b o hδ x
  change renSampleCellAddress b o δ x=p at hx
  rwa [hx] at h

def renCellBallHits (b : OrthonormalBasis (Fin d) ℝ E)
    (o : Fin d → ℝ) (δ : ℝ) (P : Finset (Fin d → ℤ)) (z : E) (r : ℝ) :
    Finset (Fin d → ℤ) :=
  P.filter fun p => (renPhysicalCell b o δ p∩closedBall z r).Nonempty

/-- All occupied cells meeting an arbitrary physical ball lie in the
corner test enlarged by d δ, so the same exponent is valid. -/
theorem renCellBallHits_bound (b : OrthonormalBasis (Fin d) ℝ E)
    (o : Fin d → ℝ) {δ : ℝ} (hδ : 0<δ)
    (P : Finset (Fin d → ℤ)) (K t : ℝ) (hK : 0≤K) (ht : 0≤t)
    (hcorner : ∀ z r, δ≤r →
      (((P.filter fun p => renSampleCellCorner b o δ p∈closedBall z r).card:ℝ))
        ≤ K*(P.card:ℝ)*r^t)
    (z : E) (r : ℝ) (hr : δ≤r) :
    ((renCellBallHits b o δ P z r).card:ℝ)≤
      ((d:ℝ)+1)^t*K*(P.card:ℝ)*r^t := by
  have hd : 0≤(d:ℝ) := Nat.cast_nonneg _
  have hsub : renCellBallHits b o δ P z r ⊆
      P.filter fun p => renSampleCellCorner b o δ p∈closedBall z (r+(d:ℝ)*δ) := by
    intro p hp
    obtain ⟨hp,x,hx,hy⟩ := Finset.mem_filter.mp hp
    have hh := renPhysicalCell_corner_near b o hδ p x hx
    have hy' := mem_closedBall.mp hy
    refine Finset.mem_filter.mpr ⟨hp,mem_closedBall.mpr ?_⟩
    have ht := dist_triangle (renSampleCellCorner b o δ p) x z
    rw [dist_comm (renSampleCellCorner b o δ p) x] at ht
    linarith
  have hr' : δ≤r+(d:ℝ)*δ := by nlinarith
  calc
    _ ≤ (((P.filter fun p => renSampleCellCorner b o δ p∈closedBall z (r+(d:ℝ)*δ)).card:ℝ)) :=
      by exact_mod_cast Finset.card_le_card hsub
    _ ≤ K*(P.card:ℝ)*(r+(d:ℝ)*δ)^t := hcorner _ _ hr'
    _ ≤ K*(P.card:ℝ)*(((d:ℝ)+1)*r)^t := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow (by nlinarith : 0≤r+(d:ℝ)*δ) _ ht
      nlinarith
    _ = _ := by rw [Real.mul_rpow (by positivity) (hδ.le.trans hr)]; ring

/-- Any actual coordinate box of side r lies in a physical ball of
radius (d+1)r around its lifted lower corner. -/
theorem renCoordinateBox_ball (b : OrthonormalBasis (Fin d) ℝ E)
    (o : Fin d → ℝ) {r : ℝ} (hr : 0≤r) (x : E)
    (hx : ∀ i, o i≤b.repr x i ∧ b.repr x i<o i+r) :
    dist x (renGraphLift b o)≤((d:ℝ)+1)*r := by
  rw [dist_eq_norm]
  have h := renGraphLift_coord_bound b ((fun i => b.repr x i)-o) hr
    (fun i => by
      change |b.repr x i-o i|≤r
      have hh := hx i
      exact abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩)
  rw [renGraphLift_sub,renGraphLift_repr] at h
  exact h.trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) d])

/-- The actual half-open coordinate cube test needed in Ren Definition
2.3 follows from a physical corner-ball bound with a dimension-only
factor. It is valid for arbitrary translated cubes and all r≥δ. -/
theorem renCellCubeHits_bound (b : OrthonormalBasis (Fin d) ℝ E)
    (o : Fin d → ℝ) {δ : ℝ} (hδ : 0<δ)
    (P : Finset (Fin d → ℤ)) (K t : ℝ) (hK : 0≤K) (ht : 0≤t)
    (hcorner : ∀ z r, δ≤r →
      (((P.filter fun p => renSampleCellCorner b o δ p∈closedBall z r).card:ℝ))
        ≤ K*(P.card:ℝ)*r^t)
    (c : Fin d → ℝ) (r : ℝ) (hr : δ≤r) :
    (((P.filter fun p => (renPhysicalCell b o δ p∩
        {x | ∀ i, c i≤b.repr x i ∧ b.repr x i<c i+r}).Nonempty).card:ℝ))≤
      ((d:ℝ)+1)^(2*t)*K*(P.card:ℝ)*r^t := by
  have hsub : P.filter (fun p => (renPhysicalCell b o δ p∩
      {x | ∀ i, c i≤b.repr x i ∧ b.repr x i<c i+r}).Nonempty) ⊆
      renCellBallHits b o δ P (renGraphLift b c) (((d:ℝ)+1)*r) := by
    intro p hp
    obtain ⟨hp,x,hx,hy⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp,x,hx,mem_closedBall.mpr
      (renCoordinateBox_ball b c (hδ.le.trans hr) x hy)⟩
  have hrs : δ≤((d:ℝ)+1)*r := by nlinarith [Nat.cast_nonneg (α:=ℝ) d]
  refine (show _ ≤ ((renCellBallHits b o δ P (renGraphLift b c)
      (((d:ℝ)+1)*r)).card:ℝ) by exact_mod_cast Finset.card_le_card hsub).trans ?_
  apply (renCellBallHits_bound b o hδ P K t hK ht hcorner _ _ hrs).trans_eq
  rw [Real.mul_rpow (by positivity) (hδ.le.trans hr),
    show 2*t=t+t by ring,Real.rpow_add (by positivity : 0<(d:ℝ)+1)]
  ring

end
end Falconer
