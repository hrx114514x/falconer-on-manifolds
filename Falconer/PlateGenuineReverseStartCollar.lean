import Falconer.PlateAmbientActual
import Falconer.RadialLogCollarStart
import Falconer.MetricLogShared
import Falconer.PlateReverseRay
open Set MeasureTheory Metric Filter
open scoped ENNReal NNReal ContDiff InnerProductSpace
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- A genuine common spray/inverse collar supplies the exact backwards
Log derivative on both endpoint orders, and a fixed starting-cap
inverse chart on the same small physical ball. -/
theorem plateGenuine_reverse_start_collar
    {G : E→E→L[ℝ] E} {U : Set E}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hp : ∀ x∈U, ∀ v≠0, 0<⟪G x v,v⟫_ℝ)
    (x₀ : E) (S T : Set (E×E)) (hS : IsOpen S) (hT : IsOpen T)
    (hS0 : (x₀,0)∈S) (hT0 : (x₀,x₀)∈T)
    (Exp Log : E×E→E) (Ray : ℝ×(E×E)→E×E)
    (hExp : ContDiffOn ℝ ∞ Exp S) (hLog : ContDiffOn ℝ ∞ Log T)
    (hRay : ContDiffOn ℝ ∞ Ray (Ioo (-2:ℝ) 2 ×ˢ S))
    (hr : ∀ p∈T, (p.1,Log p)∈S ∧ Exp (p.1,Log p)=p.2)
    (hl : ∀ z∈S, (z.1,Exp z)∈T ∧ Log (z.1,Exp z)=z.2)
    (hzero : ∀ x, (x,0)∈S → Exp (x,0)=x)
    (hscale : ∀ z∈S, ∀ t, |t|≤1 → (Ray (t,z)).1=Exp (scaleSprayVelocity t z))
    (hF : ∀ z∈S, Ray (0,z)=z ∧
      ∀ t∈Ioo (-2:ℝ) 2, (Ray (t,z)).1∈U ∧
        HasDerivAt (fun s=>(Ray (s,z)).1) (Ray (t,z)).2 t ∧
        HasDerivAt (fun s=>(Ray (s,z)).2)
          (-metricSprayCoefficient G (Ray (t,z)).1 (Ray (t,z)).2 (Ray (t,z)).2) t) :
    ∃ δ>0, ∃ L R : ℝ≥0, 0<L ∧ 0<R ∧
    (∀ x∈closedBall x₀ δ, LipschitzOnWith L (fun v=>Exp (x,v)) (closedBall (0:E) (R:ℝ))) ∧
    (∀ x∈closedBall x₀ δ, ∀ y∈closedBall x₀ δ, x≠y →
      Log (x,y)≠0 ∧ ‖Log (x,y)‖≤R ∧ Exp (x,Log (x,y))=y) ∧
    (closedBall x₀ δ ×ˢ closedBall x₀ δ ⊆ T) ∧
    ∀ p∈closedBall x₀ δ ×ˢ closedBall x₀ δ,
      fderiv ℝ (fun q=>Log (p.1,q)) p.2 (Log (p.2,p.1)) = -Log p := by
  obtain ⟨δ₁,hδ₁,L,R,hL,hR,hLip,hInverse⟩ :=
    radialLog_collar_uniform Exp Log hS hT hExp hLog x₀ hS0 hT0 hr hl hzero
  obtain ⟨T₀,hT₀,hT₀0,hT₀T,hrev⟩ :=
    metricLog_radius_flow_reverse hU hG hp x₀ S T hS hT hS0 hT0
      Exp Log Ray hLog hRay hr hl hzero hscale hF
  obtain ⟨a,ha,haT⟩ := Metric.isOpen_iff.mp hT₀ _ hT₀0
  let δ := min δ₁ (a/2)
  have hδ : 0<δ := lt_min hδ₁ (half_pos ha)
  have hδ₁' : δ≤δ₁ := min_le_left _ _
  have hbox : closedBall x₀ δ ×ˢ closedBall x₀ δ ⊆ T₀ := by
    intro p hp
    apply haT
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    have hh : δ<a := (min_le_right _ _).trans_lt (half_lt_self ha)
    exact ⟨(mem_closedBall.mp hp.1).trans_lt hh,(mem_closedBall.mp hp.2).trans_lt hh⟩
  refine ⟨δ,hδ,L,R,hL,hR,?_,?_,hbox.trans hT₀T,?_⟩
  · intro x hx
    exact hLip x (closedBall_subset_closedBall hδ₁' hx)
  · intro x hx y hy hxy
    exact hInverse x (closedBall_subset_closedBall hδ₁' hx) y (closedBall_subset_closedBall hδ₁' hy) hxy
  · intro p pp
    have hh := hrev p (hbox pp)
    exact plate_shared_reverse_log_derivative Log Ray p.1 p.2 hh.2.2.2.1 hh.2.2.2.2

/-- On disjoint compact original boxes a continuous nonvanishing Log
has one genuine strictly positive separation constant for both
orientations. No independently postulated quantitative separation. -/
theorem plateGenuine_box_log_lower
    (Log : E×E→E) (T : Set (E×E)) (hLog : ContinuousOn Log T)
    (X Y : Set E) (hX : IsCompact X) (hY : IsCompact Y)
    (hXY : X×ˢY⊆T) (hYX : Y×ˢX⊆T)
    (hn : ∀ p∈(X×ˢY)∪(Y×ˢX),Log p≠0) :
    ∃ δ>0, (∀ p∈X×ˢY,δ≤‖Log p‖) ∧ (∀ p∈Y×ˢX,δ≤‖Log p‖) := by
  let K := (X×ˢY)∪(Y×ˢX)
  have hK : IsCompact K := (hX.prod hY).union (hY.prod hX)
  have hKT : K⊆T := union_subset hXY hYX
  by_cases hne:K.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hK.exists_isMinOn hne ((hLog.mono hKT).norm)
    refine ⟨‖Log p‖,norm_pos_iff.mpr (hn p hp),?_,?_⟩
    · intro q hq
      exact hmin (Or.inl hq)
    · intro q hq
      exact hmin (Or.inr hq)
  · have he : K=∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨1,zero_lt_one,?_,?_⟩
    · intro p hp
      have hh : p∈K := Or.inl hp
      rw [he] at hh
      exact hh.elim
    · intro p hp
      have hh : p∈K := Or.inr hp
      rw [he] at hh
      exact hh.elim

/-- Positive exponents for the actual initial and late plate charges
follow from the strict dimension gap, with a common choice for both
original marginals. -/
theorem plateGenuine_choose_exponents (dim s k : ℝ) (hdim : 0≤dim)
    (hgap : 0<s-k+1) :
    ∃ α b : ℝ, 0<α ∧ α<1 ∧ 0<b ∧ 0<s-k+1-2*dim*α-8*b/α := by
  let g := s-k+1
  let α := min (1/2:ℝ) (g/(8*(dim+1)))
  have hα : 0<α := lt_min (by norm_num) (div_pos hgap (by positivity))
  have hα1 : α<1 := (min_le_left _ _).trans_lt (by norm_num)
  let b := g*α/64
  have hb : 0<b := by dsimp [b]; positivity
  have hαg : α*(8*(dim+1))≤g := (le_div_iff₀ (by positivity : 0<8*(dim+1))).mp (min_le_right _ _)
  have he : 8*b/α=g/8 := by dsimp [b]; field_simp [hα.ne']; ring
  refine ⟨α,b,hα,hα1,hb,?_⟩
  rw [he]
  change 0<g-2*dim*α-g/8
  have hg : 0<g := hgap
  have he2 : 2*dim*α≤g/4 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    calc
      _ = α*(8*(dim+1))-8*α := by ring
      _ ≤ α*(8*(dim+1)) := sub_le_self _ (by positivity)
      _ ≤ g := hαg
  linarith
end
end Falconer
