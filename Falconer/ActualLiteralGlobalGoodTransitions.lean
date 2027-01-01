import Falconer.ActualLiteralGlobalAdmissible
import Falconer.ActualLiteralHighDepthBudget
open Set MeasureTheory Metric
namespace Falconer
noncomputable section
variable {E V:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {d N:ℕ}

/-- The actual persistent original base and rank are inherited by
every child with the verified local positive-mass and symbol/geometry
packet. This is not a separate inductive descent hypothesis. -/
theorem ActualLiteralGlobalGood.child
    {ctx:ActualLiteralNamedContext E d N} {base:ℕ}
    {sep dmin dmax GM GA c:ℝ} {mOrder Ncap:ℕ}
    {η:Fin Ncap→E→ℝ} {L:Fin Ncap→(ℝ×V)≃L[ℝ] E}
    {pole:Fin Ncap→E} {T:Fin Ncap→V→ₗᵢ[ℝ] E}
    {x y:ActualLiteralFullState E V d} {k:FalconerStep}
    (hq:0<ctx.q) (hs:0<ctx.s)
    (hx:ActualLiteralGlobalGood ctx base sep dmin dmax GM GA c mOrder Ncap η L pole T x)
    (hstep:ActualNamedStep ctx.profile ctx.q ctx.s N x.frame y.frame k)
    (hP:0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube y.paths.1))
    (hQ:0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube y.paths.2))
    (hpacket:match y with
      | .raw (.positive a _ _ P Q)=>
        (∀ x∈SuffixParent ctx.basis ctx.origin ctx.cube P,
          ∀ y∈SuffixParent ctx.basis ctx.origin ctx.cube Q,sep*(2:ℝ)^(-(a:ℝ))≤dist y x) ∧
        (∀ xy:SuffixParent ctx.basis ctx.origin ctx.cube P×SuffixParent ctx.basis ctx.origin ctx.cube Q,
          dmin≤(2:ℝ)^a*ctx.distance (xy.1,xy.2)∧(2:ℝ)^a*ctx.distance (xy.1,xy.2)≤dmax)
      | .raw (.angular _ _ _ _ _ _ _ m₁ m₂)=>
        Measurable m₁∧Measurable m₂∧(∀ x,‖m₁ x‖≤1)∧(∀ x,‖m₂ x‖≤1)
      | .lifted a₀ t₀ a _ _ _ _ u w=>
        ActualLiteralPairAdmissible ctx a₀ t₀ a GM GA c mOrder η L pole T u w) :
    ActualLiteralGlobalGood ctx base sep dmin dmax GM GA c mOrder Ncap η L pole T y := by
  refine ⟨hstep.historyGood hq hs hx.1,hstep.initial_depth_mono hq hs hx.2.1,hP,hQ,?_⟩
  cases y with
  | raw z=>cases z <;> exact hpacket
  | lifted=>exact hpacket

/-- The literal original raw outer state at the chosen initial
profile cutoff has the full global invariant independently of the
later choice of angular branch. -/
theorem ActualLiteralGlobalGood.outer
    (ctx:ActualLiteralNamedContext E d N) (base:ℕ)
    (sep dmin dmax GM GA c:ℝ) (mOrder Ncap:ℕ)
    (η:Fin Ncap→E→ℝ) (L:Fin Ncap→(ℝ×V)≃L[ℝ] E)
    (pole:Fin Ncap→E) (T:Fin Ncap→V→ₗᵢ[ℝ] E)
    (hbase:base≤N) (P Q:List (Fin d→Bool))
    (hP:0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube P))
    (hQ:0<ctx.measure.real (SuffixParent ctx.basis ctx.origin ctx.cube Q))
    (m₁ m₂:E→ℂ) (hm₁:Measurable m₁) (hm₂:Measurable m₂)
    (hb₁:∀ x,‖m₁ x‖≤1) (hb₂:∀ x,‖m₂ x‖≤1) :
    ActualLiteralGlobalGood ctx base sep dmin dmax GM GA c mOrder Ncap η L pole T
      (.raw (.angular base N base N 0 P Q m₁ m₂)) :=
  ⟨ActualDescentFrame.historyGood_outer hbase,le_rfl,hP,hQ,hm₁,hm₂,hb₁,hb₂⟩

/-- Both suffix and low branches preserve the original positive
parents and the exact full-depth metric separation: their only
change is the genuine frequency and level. -/
theorem ActualLiteralGlobalGood.positive_frequency
    {ctx:ActualLiteralNamedContext E d N} {base:ℕ}
    {sep dmin dmax GM GA c:ℝ} {mOrder Ncap:ℕ}
    {η:Fin Ncap→E→ℝ} {L:Fin Ncap→(ℝ×V)≃L[ℝ] E}
    {pole:Fin Ncap→E} {T:Fin Ncap→V→ₗᵢ[ℝ] E}
    {a t i j:ℕ} {P Q:List (Fin d→Bool)} (hj:a≤j) (hjt:j≤t)
    (hx:ActualLiteralGlobalGood ctx base sep dmin dmax GM GA c mOrder Ncap η L pole T (.raw (.positive a t i P Q)))
    (hrank:j<t) :
    ActualLiteralGlobalGood ctx base sep dmin dmax GM GA c mOrder Ncap η L pole T (.raw (.positive a j (i+1) P Q)) := by
  refine ⟨?_,hx.2.1,hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2⟩
  have hh:=hx.1
  simp only [ActualDescentFrame.historyGood,ActualLiteralFullState.frame,ActualLiteralNamedState.frame,
    ActualDescentFrame.start,ActualDescentFrame.finish,ActualDescentFrame.level,ActualDescentFrame.rank] at hh ⊢
  refine ⟨hj,hjt.trans hh.2.1,?_,trivial⟩
  have h := hh.2.2.1
  omega

/-- The longest genuine remaining descriptor exists whenever the
literal angular frame is nonterminal and the direct threshold is
reached. Its anchor necessarily lies in the current frequency range. -/
theorem actualLiteral_direct_descriptor_exists (A:ℕ→ℝ) {q s N a₀ t₀ a v:ℕ}
    (hq:0<q) (hsq:s≤q) (hwidth:a+100*q<v) (hvt:v≤t₀) (hslack:t₀-v≤s)
    (hsplit:actualDescentSplit A q N s a₀ t₀ a v≤a) :
    ∃ desc∈listedMaskDescriptors A q N a₀ t₀,a<desc.1∧desc.1≤v∧
      desc.2.1=actualDescentActiveLength A q N a₀ t₀ a := by
  have hpos:0<actualDescentActiveLength A q N a₀ t₀ a := by
    by_contra! h
    unfold actualDescentSplit at hsplit
    have he:actualDescentActiveLength A q N a₀ t₀ a=0:=by omega
    simp [he] at hsplit
    omega
  obtain ⟨D,hD,ha,hL⟩ := actualDescentActiveLength_witness A hpos
  obtain ⟨b,u,hb,hu,ho,_⟩ := (mem_listedMaskDescriptors_iff A q N a₀ t₀ D).mp hD
  have hm := selecting_inner_margins hq ho.2.1
  exact ⟨D,hD,ha,by omega,hL⟩
end
end Falconer
