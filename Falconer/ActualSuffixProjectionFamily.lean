import Falconer.ActualSuffixFullConditional

open Set MeasureTheory Metric
open scoped ENNReal
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d : ℕ}

abbrev SuffixAnchorIndex (d : ℕ) := MaskDescriptor × List (Fin d→Bool)

/-- The parameter is the common actual chart direction; each descriptor
has its own original physical anchor and actual centre covector. -/
def suffixProjectionCovector
    (Φ : E×E→ℝ) (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (j : SuffixAnchorIndex d) (w : DirectionSphere E) : E→L[ℝ]ℝ :=
  fderiv ℝ (fun z => Φ ((w:E),z)) (suffixPhysicalCentre b o (C.descend j.2))

def suffixProjectionDomain (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (j : SuffixAnchorIndex d) : Set (E×E) :=
  let P := suffixPhysicalCube b o (C.descend j.2)
  if j.2.length=j.1.1 then P×ˢP else ∅

def suffixProjectionWidth (R σ J : ℝ) (i : ℕ) (j : SuffixAnchorIndex d) : ℝ :=
  directionTestWidth R σ J i (j.1.1+j.1.2.1)

def suffixProjectionRadius (R σ c : ℝ) (j : SuffixAnchorIndex d) : ℝ :=
  c/directionTestScale R σ j.1.2.1

/-- Exact original full conditional projection-test family, using
the original class law and every actual anchor cell. The prescribed
threshold retains the original mass factor. -/
def suffixOriginalProjectionTests
    (Φ : E×E→ℝ) (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (ρ : Measure E) (R σ J c : ℝ) (hc : 0<c)
    (Q : ℕ→ℕ→ℝ)
    (hodd : ∀ j (w : DirectionSphere E), suffixProjectionCovector Φ b o C j (-w) =
      -suffixProjectionCovector Φ b o C j w)
    (hgap : ∀ n j (w v : DirectionSphere E), dist w v<4*suffixProjectionRadius R σ c j →
      ∀ xy∈suffixProjectionDomain b o C j,
      ‖suffixProjectionCovector Φ b o C j v (xy.1-xy.2)-
        suffixProjectionCovector Φ b o C j w (xy.1-xy.2)‖≤
        suffixProjectionWidth R σ J n j-suffixProjectionWidth R σ J (n+1) j) :
    FullAnchorTests (SuffixAnchorIndex d) E :=
  fullAnchorProjectionTests (fun _ => ρ.prod ρ) (suffixProjectionDomain b o C)
    (fun j w xy => suffixProjectionCovector Φ b o C j w (xy.1-xy.2))
    (suffixProjectionWidth R σ J)
    (fun j => ENNReal.ofReal (Q j.1.1 (j.1.1+j.1.2.1)*
      ((2:ℝ)^j.1.2.1)⁻¹*(ρ (suffixPhysicalCube b o (C.descend j.2))).toReal^2))
    (suffixProjectionRadius R σ c) (fun j => div_pos hc (directionTestScale_pos R σ _))
    (fun j w xy => by dsimp; rw [hodd]; rfl) hgap

/-- Combine the two original families at the same descriptor/anchor
index. A projection descriptor uses exactly the projection test, while
a parallel descriptor uses exactly its original parallel test. -/
def suffixMixedTests
    (P T : FullAnchorTests (SuffixAnchorIndex d) E) :
    FullAnchorTests (SuffixAnchorIndex d) E where
  good := fun n j => if j.1.2.2 then T.good n j else P.good n j
  radius := fun j => if j.1.2.2 then T.radius j else P.radius j
  radius_pos := by intro j; cases h : j.1.2.2 <;> simp [h,P.radius_pos,T.radius_pos]
  antipodal := by intro n j w; cases h : j.1.2.2 <;> simp [h,P.antipodal,T.antipodal]
  buffer := by
    intro n j w v hv hw
    cases h : j.1.2.2
    · simp [h] at hv hw ⊢
      exact P.buffer n j w v hv hw
    · simp [h] at hv hw ⊢
      exact T.buffer n j w v hv hw

/-- Membership of the actual mixed full test exactly supplies the
original projection pair bound needed by the selected suffix step. -/
theorem suffixMixed_projection_bound
    (Φ : E×E→ℝ) (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (ρ : Measure E) (R σ J c : ℝ) (hc : 0<c) (Q : ℕ→ℕ→ℝ)
    (hodd : ∀ j (w : DirectionSphere E), suffixProjectionCovector Φ b o C j (-w) =
      -suffixProjectionCovector Φ b o C j w)
    (hgap : ∀ n j (w v : DirectionSphere E), dist w v<4*suffixProjectionRadius R σ c j →
      ∀ xy∈suffixProjectionDomain b o C j,
      ‖suffixProjectionCovector Φ b o C j v (xy.1-xy.2)-
        suffixProjectionCovector Φ b o C j w (xy.1-xy.2)‖≤
        suffixProjectionWidth R σ J n j-suffixProjectionWidth R σ J (n+1) j)
    (P : FullAnchorTests (SuffixAnchorIndex d) E) (i p t : ℕ) (hpt : p≤t)
    (z : List (Fin d→Bool)) (hz : z.length=p) (w : DirectionSphere E)
    (h : w∈(suffixMixedTests P
      (suffixOriginalProjectionTests Φ b o C ρ R σ J c hc Q hodd hgap)).good i ((p,t-p,true),z)) :
    let Y := suffixPhysicalCube b o (C.descend z)
    let B := fderiv ℝ (fun u => Φ ((w:E),u)) (suffixPhysicalCentre b o (C.descend z))
    (ρ.prod ρ) {xy∈Y×ˢY | |B (xy.1-xy.2)|≤directionTestWidth R σ J i t} ≤
      ENNReal.ofReal (Q p t*((2:ℝ)^(t-p))⁻¹*(ρ Y).toReal^2) := by
  dsimp [suffixMixedTests,suffixOriginalProjectionTests,fullAnchorProjectionTests,
    suffixProjectionCovector,suffixProjectionWidth,suffixProjectionDomain] at h
  rw [Nat.add_sub_of_le hpt] at h
  simpa only [hz,if_pos rfl,Real.norm_eq_abs] using h

theorem suffixMixed_radius_actual
    (P T : FullAnchorTests (SuffixAnchorIndex d) E) (R σ c : ℝ)
    (hP : ∀ j, P.radius j=suffixProjectionRadius R σ c j)
    (hT : ∀ j, T.radius j=suffixProjectionRadius R σ c j)
    (j : SuffixAnchorIndex d) :
    (suffixMixedTests P T).radius j=suffixProjectionRadius R σ c j := by
  dsimp [suffixMixedTests]
  rw [hP,hT]
  simp

end
end Falconer
