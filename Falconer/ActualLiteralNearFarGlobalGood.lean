import Falconer.ActualLiteralGlobalAdmissible
import Falconer.ActualLiteralFarFullParentGood

open Set Metric MeasureTheory
namespace Falconer
noncomputable section
open Classical
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [HasContDiffBump E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {d N : ℕ}

/-- Exact propagation of the global state predicate on any actual
near-selected occupied positive child: history and base follow the
literal step, endpoint metadata is retained. -/
theorem actualLiteralGlobalGood_near_lifted
    (ctx : ActualLiteralNamedContext E d N) (base : ℕ) (sep dmin dmax globalMask globalAmp c : ℝ) (mOrder Ncap : ℕ)
    (η:Fin Ncap→E→ℝ) (L:Fin Ncap→(ℝ×V)≃L[ℝ] E) (pole:Fin Ncap→E) (T:Fin Ncap→V→ₗᵢ[ℝ] E)
    (a₀ t₀ a v i : ℕ) (P Q : List (Fin d→Bool)) (u w : ActualLiteralLiftedEndpoint E V)
    (hParent : ActualLiteralGlobalGood ctx base sep dmin dmax globalMask globalAmp c mOrder Ncap η L pole T (.lifted a₀ t₀ a v i P Q u w))
    (hq : 0<ctx.q) (hs : 0<ctx.s) (hwidth : a+100*ctx.q<v) (hv : v≤N) (ha₀ : a₀≤a) (hvt : v≤t₀) (hslack : t₀-v≤ctx.s)
    (hsplit : a<actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v) :
    let b := actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v
    ∀ P' Q' (u' w' : ActualLiteralLiftedEndpoint E V),
      0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube P')→
      0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube Q')→
      ActualLiteralPairAdmissible ctx a₀ t₀ b globalMask globalAmp c mOrder η L pole T u' w'→
      ActualLiteralGlobalGood ctx base sep dmin dmax globalMask globalAmp c mOrder Ncap η L pole T (.lifted a₀ t₀ b v i P' Q' u' w') := by
  dsimp only
  intro P' Q' u' w' hP hQ hAdm
  have hstep := ActualNamedStep.near (A:=ctx.profile) (i:=i) hwidth hv ha₀ hvt hslack hsplit
  exact ⟨hstep.historyGood hq hs hParent.1,hParent.2.1.trans hsplit.le,hP,hQ,hAdm⟩

theorem actualLiteralGlobalGood_near_raw
    (ctx : ActualLiteralNamedContext E d N) (base : ℕ) (sep dmin dmax globalMask globalAmp c : ℝ) (mOrder Ncap : ℕ)
    (η:Fin Ncap→E→ℝ) (L:Fin Ncap→(ℝ×V)≃L[ℝ] E) (pole:Fin Ncap→E) (T:Fin Ncap→V→ₗᵢ[ℝ] E)
    (a₀ t₀ a v i : ℕ) (P Q : List (Fin d→Bool)) (m₁ m₂ : E→ℂ)
    (hParent : ActualLiteralGlobalGood ctx base sep dmin dmax globalMask globalAmp c mOrder Ncap η L pole T (.raw (.angular a₀ t₀ a v i P Q m₁ m₂)))
    (hq : 0<ctx.q) (hs : 0<ctx.s) (hwidth : a+100*ctx.q<v) (hv : v≤N) (ha₀ : a₀≤a) (hvt : v≤t₀) (hslack : t₀-v≤ctx.s)
    (hsplit : a<actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v) :
    let b := actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v
    ∀ P' Q',
      0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube P')→
      0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube Q')→
      ActualLiteralGlobalGood ctx base sep dmin dmax globalMask globalAmp c mOrder Ncap η L pole T (.raw (.angular a₀ t₀ b v i P' Q' m₁ m₂)) := by
  dsimp only
  intro P' Q' hP hQ
  have hstep := ActualNamedStep.near (A:=ctx.profile) (i:=i) hwidth hv ha₀ hvt hslack hsplit
  exact ⟨hstep.historyGood hq hs hParent.1,hParent.2.1.trans hsplit.le,hP,hQ,hParent.2.2.2.2⟩

/-- Actual far selected child is globally good; the genuine accepted
witness gives both strictly positive original masses and physical
separation, the exact coarse witness gives the upper distance.
The fixed global constants are compared explicitly to the same
actual root metric and cube, not arbitrary per-transition constants. -/
theorem actualLiteralGlobalGood_far
    (ctx : ActualLiteralNamedContext E d N) [IsFiniteMeasure ctx.measure]
    (base : ℕ) (sep dmin dmax globalMask globalAmp c : ℝ) (mOrder Ncap : ℕ)
    (η:Fin Ncap→E→ℝ) (L:Fin Ncap→(ℝ×V)≃L[ℝ] E) (pole:Fin Ncap→E) (T:Fin Ncap→V→ₗᵢ[ℝ] E)
    (a₀ t₀ a v i : ℕ) (x : ActualLiteralFullState E V d)
    (hx : x.frame=.angular a₀ t₀ a v i)
    (hParent : ActualLiteralGlobalGood ctx base sep dmin dmax globalMask globalAmp c mOrder Ncap η L pole T x)
    (hq : 0<ctx.q) (hs : 0<ctx.s) (hwidth : a+100*ctx.q<v) (hv : v≤N) (ha₀ : a₀≤a) (hvt : v≤t₀) (hslack : t₀-v≤ctx.s)
    (hsplit : a<actualDescentSplit ctx.profile ctx.q N ctx.s a₀ t₀ a v)
    (leaves : Finset (FrostmanCube.GridLeaf d N)) (mProf : ℕ→ℝ) (err : ℝ)
    (hLower : ∀ b≤N,∀ u:bCanonicalOccupiedPrefixes leaves b,ENNReal.ofReal (((2:ℝ)^N)^(-mProf b-err))≤ctx.measure (SuffixParent ctx.basis ctx.origin ctx.cube u.val))
    (Z : Set E) (hRoot : suffixPhysicalCube ctx.basis ctx.origin ctx.cube⊆Z)
    (m M : ℝ) (hc : 0<c) (hm : 0 < m) (hM : 0 < M)
    (hdiam : 2*Real.sqrt d*ctx.cube.side≤c/(2*M))
    (hmetric : ∀ x∈Z,∀ y∈Z,m*dist x y≤ctx.distance (x,y) ∧ ctx.distance (x,y)≤M*dist x y)
    (hSep : sep≤c/(2*M)) (hMin : dmin≤ m*c/(2*M)) (hMax : M*(2+2*Real.sqrt d*ctx.cube.side)≤dmax) :
    let Class := literalCanonicalClassSupport ctx.basis ctx.origin ctx.cube leaves
    ∀ b≤N,a<b→b<v→∀ P' Q' : List (Fin d→Bool),P'.length=b→Q'.length=b→
      (∃ p:E×E,p.1∈SuffixParent ctx.basis ctx.origin ctx.cube P'∩Class ∧
        p.2∈SuffixParent ctx.basis ctx.origin ctx.cube Q'∩Class ∧ c/(2:ℝ)^b≤ctx.distance p)→
      (∃ p:E×E,p.1∈SuffixParent ctx.basis ctx.origin ctx.cube P'∧p.2∈SuffixParent ctx.basis ctx.origin ctx.cube Q'∧
        dist p.1 p.2≤(2/ctx.cube.side)*(ctx.cube.side/(2:ℝ)^b))→
      ActualLiteralGlobalGood ctx base sep dmin dmax globalMask globalAmp c mOrder Ncap η L pole T (.raw (.positive b v (i+1) P' Q')) := by
  dsimp only
  intro b hb hab hbv P' Q' hP hQ hAccept hClose
  have hstep := ActualNamedStep.far (A:=ctx.profile) (i:=i) hwidth hv ha₀ hvt hslack hsplit hab hbv
  have hparHist : (ActualDescentFrame.angular a₀ t₀ a v i).historyGood N ctx.s := hx ▸ hParent.1
  have hbase : base≤a := by simpa [hx,ActualDescentFrame.start] using hParent.2.1
  have hClose' : ∃ p:E×E,p.1∈SuffixParent ctx.basis ctx.origin ctx.cube P' ∧ p.2∈SuffixParent ctx.basis ctx.origin ctx.cube Q' ∧ dist p.1 p.2≤2/(2:ℝ)^b := by
    obtain ⟨p,h₁,h₂,hD⟩ := hClose
    refine ⟨p,h₁,h₂,hD.trans_eq ?_⟩
    field_simp [ctx.cube.pos.ne'] <;> ring
  obtain ⟨_,_,_,hPpos,hQpos,_,_,hseparation,hmetric'⟩ :=
    actualLiteralFar_full_parent_good ctx.measure ctx.basis ctx.origin ctx.cube leaves b hb P' Q' hP hQ mProf err (hLower b hb)
      Z hRoot ctx.distance c m M 2 hc hm hM (by norm_num) hdiam hmetric hAccept hClose'
  exact ⟨hstep.historyGood hq hs hparHist,hbase.trans hab.le,hPpos,hQpos,
    fun x hx y hy=>(mul_le_mul_of_nonneg_right hSep (by positivity)).trans (hseparation x hx y hy),
    fun xy=>⟨hMin.trans (hmetric' xy).1,((hmetric' xy).2).trans hMax⟩⟩
end
end Falconer
