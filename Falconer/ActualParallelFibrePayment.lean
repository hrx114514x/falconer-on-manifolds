import Falconer.ActualOriginalDirectionFibre
import Falconer.ParallelDirectionMean
import Falconer.ActualRetainedSphereMask

open Set MeasureTheory Metric
open scoped ENNReal ContDiff
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The ambient pushforward of the exact original sphere fibre has
the very cap estimate supplied by the original radial preparation;
this measures all ambient centres, not only realised parameters. -/
theorem originalSphereFibre_ambient_cap
    (μ ν : Measure E) (G : Set (E×E)) (hG : MeasurableSet G)
    (w : E×E→DirectionSphere E) (hw : Measurable w) (x : E) (u : E) (r : ℝ) :
    ((originalSphereFibre ν G w x).map ((↑):DirectionSphere E→E)) (closedBall u r)=
      radialOriginalPinTest μ ν (fun x y=>(w (x,y):E)) (fun y x=>(w (x,y):E)) G
        (Sum.inl (x,u)) r := by
  rw [Measure.map_apply measurable_subtype_coe isClosed_closedBall.measurableSet]
  unfold originalSphereFibre OriginalFibreDeletion.directionLaw
  have hcur : Measurable (fun y:E=>w (x,y)) := hw.comp measurable_prodMk_left
  rw [Measure.map_apply hcur (measurable_subtype_coe isClosed_closedBall.measurableSet),
    Measure.restrict_apply (hcur (measurable_subtype_coe isClosed_closedBall.measurableSet))]
  unfold radialOriginalPinTest OriginalFibreDeletion.fibre
  congr 1
  ext y
  simp only [mem_inter_iff,mem_preimage,mem_setOf_eq]
  exact and_comm

/-- Actual one-sign parallel count event is the pullback of the
ambient finite test count with the same candidates and covectors.
The other sign is handled by the antipodal image of this law. -/
theorem retainedPhysicalParallel_bad_single_eq {L : Type*} [DecidableEq L]
    (s : Finset L) (Ψ : ℝ×(E×E)→ℝ) (e : ℝ) (point : L→E) (a : L)
    (r width : ℝ) (T : ℝ≥0∞) (ν : Measure (DirectionSphere E))
    (F : E→L→E)
    (hF : ∀ u : DirectionSphere E,∀ l,F u l=retainedPhysicalB Ψ e point u l)
    (hcont : ∀ l,Measurable (fun u=>F u l)) :
    ν {u | T<retainedPhysicalParallelCount s Ψ e point a r width u} ≤
      (ν.map ((↑):DirectionSphere E→E))
        {u | T≤parallelTestCount (retainedPhysicalParallelLocal s e point a r)
          (fun l=>{v | ‖v‖=1 ∧ ‖F v l-F v a‖≤width}) u} := by
  have hmeas : MeasurableSet {u | T≤parallelTestCount (retainedPhysicalParallelLocal s e point a r)
          (fun l=>{v | ‖v‖=1 ∧ ‖F v l-F v a‖≤width}) u} := by
    apply measurableSet_le measurable_const
    unfold parallelTestCount
    exact Finset.measurable_sum _ (fun l hl=>measurable_const.indicator
      ((continuous_norm.measurable (measurableSet_singleton (1:ℝ))).inter (((hcont l).sub (hcont a)).norm measurableSet_Iic)))
  rw [Measure.map_apply measurable_subtype_coe hmeas]
  apply measure_mono
  intro u hu
  change T≤parallelTestCount (retainedPhysicalParallelLocal s e point a r)
    (fun l=>{v | ‖v‖=1 ∧ ‖F v l-F v a‖≤width}) u
  have he : parallelTestCount (retainedPhysicalParallelLocal s e point a r)
    (fun l=>{v | ‖v‖=1 ∧ ‖F v l-F v a‖≤width}) (u:E) =
      retainedPhysicalParallelCount s Ψ e point a r width u := by
    unfold parallelTestCount retainedPhysicalParallelCount
    apply Finset.sum_congr rfl
    intro l hl
    simp only [Set.indicator_apply,Set.mem_setOf_eq,hF,mem_sphere_zero_iff_norm.mp u.property,true_and]
  rw [he]
  exact le_of_lt hu

/-- Both angular signs are tested against the exact original data.
If the phase is odd, the count is literally even, so no duplicate
loss or replacement of the original angular law is needed. -/
theorem retainedPhysicalParallelGood_bad_le
    {L : Type*} [DecidableEq L] (s : Finset L) (Ψ : ℝ×(E×E)→ℝ)
    (e : ℝ) (point : L→E) (a : L) (r width : ℝ) (T : ℝ≥0∞)
    (ν : Measure (DirectionSphere E)) (F : E→L→E)
    (hF : ∀ u : DirectionSphere E,∀ l,F u l=retainedPhysicalB Ψ e point u l)
    (hodd : ∀ u : DirectionSphere E,∀ l,retainedPhysicalB Ψ e point (-u) l=
      -retainedPhysicalB Ψ e point u l)
    (hcont : ∀ l,Measurable (fun u=>F u l)) :
    ν (retainedPhysicalParallelGood s Ψ e point a r width T)ᶜ≤
      (ν.map ((↑):DirectionSphere E→E))
        {u | T≤parallelTestCount (retainedPhysicalParallelLocal s e point a r)
          (fun l=>{v | ‖v‖=1 ∧ ‖F v l-F v a‖≤width}) u} := by
  have he (u:DirectionSphere E) : retainedPhysicalParallelCount s Ψ e point a r width (-u)=
      retainedPhysicalParallelCount s Ψ e point a r width u := by
    have hnorm (x y:E) : ‖-x - -y‖=‖x-y‖ := by
      rw [show -x - -y= -(x-y) by abel,norm_neg]
    simp only [retainedPhysicalParallelCount_eq,hodd,hnorm]
    congr 2
    ext l
    simp
  have h : (retainedPhysicalParallelGood s Ψ e point a r width T)ᶜ=
      {u | T<retainedPhysicalParallelCount s Ψ e point a r width u} := by
    ext u
    simp [retainedPhysicalParallelGood,he,not_le]
  rw [h]
  exact retainedPhysicalParallel_bad_single_eq s Ψ e point a r width T ν F hF hcont

/-- Physical anchored parallel good set, evaluated on the original
sphere law, with the manuscript's dyadic annulus counting bound.
Both signs use one exact odd physical covector; the original
ambient cap measure is the pushforward of this very sphere law. -/
theorem retainedPhysicalParallelGood_ambient_markov
    {L : Type*} [DecidableEq L] (s : Finset L) (Ψ : ℝ×(E×E)→ℝ)
    (e : ℝ) (point : L→E) (a : L) (ha : a∈s)
    {r width : ℝ} (hr : 0≤r) (T : ℝ≥0∞)
    (ν : Measure (DirectionSphere E)) [IsFiniteMeasure ν] (hν : ν univ≤1)
    (F : E→L→E) (hF : ∀ u : DirectionSphere E,∀ l,F u l=retainedPhysicalB Ψ e point u l)
    (hodd : ∀ u : DirectionSphere E,∀ l,retainedPhysicalB Ψ e point (-u) l=
      -retainedPhysicalB Ψ e point u l)
    (hcont : ∀ l,Measurable (fun u=>F u l))
    (q : L→E) (m : ℕ→ℝ) {g p N : ℕ} (hgp : g≤p) (hp : p≤N)
    {S K C A k c w R : ℝ} (hS : 0≤S) (hK : 0≤K) (hC : 1≤C)
    (hA : 1≤A) (hcw : c*w≤A) (hc : 0≤c) (hw : 0≤w) (hR : 2≤R)
    (htau : width≤w*(2:ℝ)^(-(p:ℝ)))
    (hcap : ∀ x : E,∀ r, (2:ℝ)^(-(N:ℝ)) ≤ r → r≤1 →
      (ν.map ((↑):DirectionSphere E→E)) (closedBall x r)≤ENNReal.ofReal (C*r^S))
    (hlo : ∀ l∈(retainedPhysicalParallelLocal s e point a r).erase a,
      (2:ℝ)^(-(p:ℝ))≤dist (e•point l) (e•point a))
    (hhi : ∀ l∈(retainedPhysicalParallelLocal s e point a r).erase a,
      dist (e•point l) (e•point a)≤R*(2:ℝ)^(-(g:ℝ)))
    (hactual : ∀ l∈(retainedPhysicalParallelLocal s e point a r).erase a,
      ∀ (ww:E), ‖ww‖ = 1 → ‖F ww l-F ww a‖ ≤ width →
        dist ww (q l)≤c*width/dist (e•point l) (e•point a) ∨
        dist ww (-q l)≤c*width/dist (e•point l) (e•point a))
    (hcount : ∀ j∈Finset.Icc g p,
      (((retainedPhysicalParallelLocal s e point a r).filter
        (fun l=>dist (e•point l) (e•point a)≤R*(2:ℝ)^(-(j:ℝ)))).card:ℝ)≤K*(2:ℝ)^(m p-m j))
    (hprof : ∀ j∈Finset.Icc g p,m p-S*(p:ℝ)-(m j-S*(j:ℝ))≤k) :
    T*ν (retainedPhysicalParallelGood s Ψ e point a r width T)ᶜ≤
      1+((Finset.Icc g p).card:ℝ≥0∞)*ENNReal.ofReal (K*(2*C*A^S)*(2:ℝ)^k) := by
  let localS := retainedPhysicalParallelLocal s e point a r
  let μ := ν.map ((↑):DirectionSphere E→E)
  let D (l:L) : Set E := {v | ‖v‖=1 ∧ ‖F v l-F v a‖≤width}
  have ha' : a∈localS := by
    unfold localS retainedPhysicalParallelLocal
    exact Finset.mem_filter.mpr ⟨ha,by simpa using hr⟩
  have hm : ∀ l∈localS,MeasurableSet (D l) := fun l hl=>
    (continuous_norm.measurable (measurableSet_singleton (1:ℝ))).inter (((hcont l).sub (hcont a)).norm measurableSet_Iic)
  have hμ : μ univ≤1 := by
    dsimp [μ]
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ]
    exact hν
  have H := parallelTest_actual_annuli_bad_mass localS a ha' (fun l=>e•point l) F D μ hm q m hgp hp hμ
    hS hK hC hA hcw hc hw hR htau hcap hlo hhi hactual (fun l hl ww hww=>hww) hcount hprof T
  exact (mul_le_mul_left' (retainedPhysicalParallelGood_bad_le s Ψ e point a r width T ν F hF hodd hcont) T).trans H

/-- Numeric payment of the exact true original parallel annular count,
including the broadened test width and cap loss. A fixed constant
and one additional positive slack power make the bad mass ≤R^-σ. -/
theorem actual_parallel_count_bad_power {R σ k loss S K₀ A₀ : ℝ}
    (hR : 1≤R) (hσ : 0≤σ) (hk : 0≤k) (hloss : 0≤loss)
    (hS : 0≤S) (hK₀ : 0≤K₀) (hA₀ : 0≤A₀)
    {K C A : ℝ} (hK : 0≤K) (hC : 0≤C) (hA : 0≤A)
    (J : ℕ) (hJ : (J:ℝ)≤R^σ) (hKb : K≤K₀*R^loss)
    (hCb : C≤R^σ) (hAb : A≤A₀*R^(500*σ))
    (T : ℝ≥0∞) (hT :
      ENNReal.ofReal ((1+2*K₀*A₀^S)*R^(k+loss+(500*S+3)*σ))≤T)
    (bad : ℝ≥0∞) (hbad : T*bad≤
      1+(J:ℝ≥0∞)*ENNReal.ofReal (K*(2*C*A^S)*R^k)) :
    bad≤ENNReal.ofReal (R^(-σ)) := by
  have hRp : 0<R := zero_lt_one.trans_le hR
  have hpow : A^S≤(A₀*R^(500*σ))^S := Real.rpow_le_rpow hA hAb hS
  rw [Real.mul_rpow hA₀ (by positivity),←Real.rpow_mul hRp.le] at hpow
  have hterm : (J:ℝ)*(K*(2*C*A^S)*R^k)≤
      2*K₀*A₀^S*R^(k+loss+(500*S+2)*σ) := by
    calc
      _ ≤ R^σ*((K₀*R^loss)*(2*R^σ*(A₀^S*R^(500*σ*S)))*R^k) := by gcongr
      _ = _ := by
        rw [show R^(k+loss+(500*S+2)*σ)=R^k*R^loss*R^(500*σ*S)*R^σ*R^σ by
          rw [←Real.rpow_add hRp,←Real.rpow_add hRp,←Real.rpow_add hRp,←Real.rpow_add hRp]
          congr 1
          ring]
        ring
  have hone : 1≤R^(k+loss+(500*S+2)*σ) := Real.one_le_rpow hR (by positivity)
  have hmass : ENNReal.ofReal ((1+2*K₀*A₀^S)*R^(k+loss+(500*S+3)*σ))*bad≤
      ENNReal.ofReal ((1+2*K₀*A₀^S)*R^(k+loss+(500*S+2)*σ)) := by
    refine (mul_le_mul_right' hT bad).trans (hbad.trans ?_)
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_one,
      ←ENNReal.ofReal_add (by norm_num) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [hterm,hone])
  have hpos : 0<(1+2*K₀*A₀^S)*R^(k+loss+(500*S+3)*σ) := by positivity
  apply (ENNReal.mul_le_mul_left (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top).mp
  refine hmass.trans_eq ?_
  rw [←ENNReal.ofReal_mul (by positivity)]
  congr 1
  calc
    _ = (1+2*K₀*A₀^S)*R^(k+loss+(500*S+3)*σ+ -σ) := by congr 1; ring
    _ = _ := by rw [Real.rpow_add hRp]; ring

end
end Falconer
