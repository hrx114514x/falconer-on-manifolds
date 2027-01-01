import Falconer.ActualClassAnchorCount
import Falconer.ActualParallelFibrePayment
import Falconer.ActualRetainedUniformParallel
import Falconer.ActualSuffixCanonicalMixedTests
open Set MeasureTheory Metric
open scoped ENNReal ContDiff InnerProductSpace
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]


/-- True odd eikonal phase has an even angular derivative, so the two
signed old parallel tests coincide exactly. -/
theorem retainedPhysicalParallelGood_bad_le_even {L : Type*} [DecidableEq L]
    (s : Finset L) (Ψ : ℝ×(E×E)→ℝ) (e : ℝ) (point : L→E)
    (a:L) (r width:ℝ) (T:ℝ≥0∞) (ν:Measure (DirectionSphere E))
    (F:E→L→E) (hF:∀ u:DirectionSphere E,∀ l,F u l=retainedPhysicalB Ψ e point u l)
    (heven:∀ u:DirectionSphere E,∀ l,retainedPhysicalB Ψ e point (-u) l=retainedPhysicalB Ψ e point u l)
    (hcont:∀ l,Measurable (fun u=>F u l)) :
    ν (retainedPhysicalParallelGood s Ψ e point a r width T)ᶜ≤
      (ν.map ((↑):DirectionSphere E→E))
        {u | T≤parallelTestCount (retainedPhysicalParallelLocal s e point a r)
          (fun l=>{v | ‖v‖=1 ∧ ‖F v l-F v a‖≤width}) u} := by
  rw [retainedPhysicalParallelGood_of_even s Ψ e point a r width T heven]
  have he : {u | retainedPhysicalParallelCount s Ψ e point a r width u≤T}ᶜ=
      {u | T<retainedPhysicalParallelCount s Ψ e point a r width u} := by
    ext u
    simp only [mem_compl_iff,mem_setOf_eq,not_le]
  rw [he]
  exact retainedPhysicalParallel_bad_single_eq s Ψ e point a r width T ν F hF hcont

/-- Actual lattice centres may be in a fixed root cube of any positive
physical side. Normalize just the distance used for annular indices;
the exact original physical covectors and candidate set are not altered. -/
theorem retainedPhysicalParallelGood_ambient_markov_scaled
    {L : Type*} [DecidableEq L] (s : Finset L) (Ψ : ℝ×(E×E)→ℝ)
    (e scale : ℝ) (point : L→E) (a : L) (ha : a∈s)
    {r width : ℝ} (hr : 0≤r) (T : ℝ≥0∞)
    (ν : Measure (DirectionSphere E)) [IsFiniteMeasure ν] (hν : ν univ≤1)
    (F : E→L→E) (hF : ∀ u : DirectionSphere E,∀ l,F u l=retainedPhysicalB Ψ e point u l)
    (heven : ∀ u : DirectionSphere E,∀ l,retainedPhysicalB Ψ e point (-u) l=
      retainedPhysicalB Ψ e point u l)
    (hcont : ∀ l,Measurable (fun u=>F u l))
    (q : L→E) (m : ℕ→ℝ) {g p N : ℕ} (hgp : g≤p) (hp : p≤N)
    {S K C A k c w R : ℝ} (hS : 0≤S) (hK : 0≤K) (hC : 1≤C)
    (hA : 1≤A) (hcw : c*w≤A) (hc : 0≤c) (hw : 0≤w) (hR : 2≤R)
    (htau : width≤w*(2:ℝ)^(-(p:ℝ)))
    (hcap : ∀ x : E,∀ r, (2:ℝ)^(-(N:ℝ)) ≤ r → r≤1 →
      (ν.map ((↑):DirectionSphere E→E)) (closedBall x r)≤ENNReal.ofReal (C*r^S))
    (hlo : ∀ l∈(retainedPhysicalParallelLocal s e point a r).erase a,
      (2:ℝ)^(-(p:ℝ))≤dist (scale⁻¹ • (e•point l)) (scale⁻¹ • (e•point a)))
    (hhi : ∀ l∈(retainedPhysicalParallelLocal s e point a r).erase a,
      dist (scale⁻¹ • (e•point l)) (scale⁻¹ • (e•point a))≤R*(2:ℝ)^(-(g:ℝ)))
    (hactual : ∀ l∈(retainedPhysicalParallelLocal s e point a r).erase a,
      ∀ (ww:E), ‖ww‖ = 1 → ‖F ww l-F ww a‖ ≤ width →
        dist ww (q l)≤c*width/dist (scale⁻¹ • (e•point l)) (scale⁻¹ • (e•point a)) ∨
        dist ww (-q l)≤c*width/dist (scale⁻¹ • (e•point l)) (scale⁻¹ • (e•point a)))
    (hcount : ∀ j∈Finset.Icc g p,
      (((retainedPhysicalParallelLocal s e point a r).filter
        (fun l=>dist (scale⁻¹ • (e•point l)) (scale⁻¹ • (e•point a))≤R*(2:ℝ)^(-(j:ℝ)))).card:ℝ)≤K*(2:ℝ)^(m p-m j))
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
  have H := parallelTest_actual_annuli_bad_mass localS a ha' (fun l=>scale⁻¹ • (e•point l)) F D μ hm q m hgp hp hμ
    hS hK hC hA hcw hc hw hR htau hcap hlo hhi hactual (fun l hl ww hww=>hww) hcount hprof T
  exact (mul_le_mul_left' (retainedPhysicalParallelGood_bad_le_even s Ψ e point a r width T ν F hF heven hcont) T).trans H


/-- Physical centers of distinct actual occupied prefixes are separated
by at least their true original cell side. -/
theorem actual_class_prefix_center_separation
    {d N p : ℕ} (hp:p≤N) (b : OrthonormalBasis (Fin d) ℝ E) (o : E) (C : FrostmanCube d)
    (leaves : Finset (FrostmanCube.GridLeaf d N)) (u v : bCanonicalOccupiedPrefixes leaves p)
    (hne : u≠v) :
    C.side/(2:ℝ)^p≤dist (suffixPhysicalCentre b o (C.descend u.val))
      (suffixPhysicalCentre b o (C.descend v.val)) := by
  have hu := bCanonicalOccupied_length leaves p hp u
  have hv := bCanonicalOccupied_length leaves p hp v
  have hh : 0<C.side/(2:ℝ)^p := div_pos C.pos (by positivity)
  have hcode : FrostmanCube.code u.val ≠ FrostmanCube.code v.val := by
    intro h
    exact hne (Subtype.ext (C.code_inj_at_depth _ _ (hu.trans hv.symm) h))
  have ⟨i,hi⟩ : ∃ i, FrostmanCube.code u.val i≠FrostmanCube.code v.val i := by
    by_contra h
    push_neg at h
    exact hcode (funext h)
  have hz : (1:ℤ)≤|FrostmanCube.code u.val i-FrostmanCube.code v.val i| := by
    have := abs_pos.mpr (sub_ne_zero.mpr hi)
    omega
  have H := retainedGridCenter_coordinate_le b (suffixCanonicalLatticeOrigin b o C p) hh
    (FrostmanCube.code u.val) (FrostmanCube.code v.val) i
  rw [suffixCanonicalLattice_center b o C u.val p hu,suffixCanonicalLattice_center b o C v.val p hv,
    inv_mul_eq_div] at H
  have hzR : (1:ℝ)≤((|FrostmanCube.code u.val i-FrostmanCube.code v.val i|:ℤ):ℝ) := by exact_mod_cast hz
  simpa only [one_mul] using (le_div_iff₀ hh).mp (hzR.trans H)

theorem actual_normalized_class_center_dist {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (o : E) (C : FrostmanCube d) {e : ℝ} (he : 0<e) (u v : List (Fin d→Bool)) :
    dist (C.side⁻¹ • (e • (e⁻¹ • suffixPhysicalCentre b o (C.descend u))))
         (C.side⁻¹ • (e • (e⁻¹ • suffixPhysicalCentre b o (C.descend v))))=
      dist (suffixPhysicalCentre b o (C.descend u)) (suffixPhysicalCentre b o (C.descend v))/C.side := by
  simp only [smul_smul e e⁻¹,mul_inv_cancel₀ he.ne',one_smul]
  -- rewrite only the outer common scalar, not the inner point definition
  change dist (C.side⁻¹ • suffixPhysicalCentre b o (C.descend u)) (C.side⁻¹ • suffixPhysicalCentre b o (C.descend v)) = _
  simp only [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr C.pos),div_eq_inv_mul]

/-- True original occupied canonical parallel test Markov bound. The
actual phase yields the two caps and even angular derivative, and the
actual original class mass ratio yields the annulus counts. Only
regular-model upper/lower masses and quantitative original angular cap
law, plus the stated numeric threshold, are supplied. -/
theorem actual_canonical_parallel_bad_markov
    (n : ℕ) [Fact (Module.finrank ℝ E=n+1)]
    {Ψ : ℝ×(E×E)→ℝ} {O B : Set E} {δ : ℝ} (hδ : 0<δ)
    (hO : IsOpen O) (hB : IsOpen B) (hcB : Convex ℝ B)
    (hΨ : ContDiffOn ℝ ∞ Ψ (Ioo (-δ) δ×ˢ(O×ˢB)))
    (hflat : ∀ q∈O,∀ x∈B,Ψ (0,(q,x))=⟪x,radialNormalize q⟫_ℝ)
    (hSphere : ∀ w:E,‖w‖=1→w∈O)
    (hinv : ∀ a∈Ioo (-δ) δ,∀ q₁∈O,∀ q₂∈O,∀ x∈B,
      radialNormalize q₁=radialNormalize q₂→Ψ (a,(q₁,x))=Ψ (a,(q₂,x)))
    (hodd : ∀ a∈Ioo (-δ) δ,∀ q∈O,-q∈O→∀ x∈B,Ψ (a,(-q,x))= -Ψ (a,(q,x)))
    (r : ℝ) (hr : closedBall (0:E) r⊆B) :
    ∃ c>0,∃ ε>0,ε≤δ ∧ ∀ e,0<e→e<ε→
    ∀ {d N p g : ℕ} (hgp : g≤p) (hp : p≤N)
    (basis : OrthonormalBasis (Fin d) ℝ E) (o : E) (C₀ : FrostmanCube d)
    (leaves : Finset (FrostmanCube.GridLeaf d N)) (a : bCanonicalOccupiedPrefixes leaves p),
    let point (j : bCanonicalOccupiedPrefixes leaves p) := e⁻¹ • suffixPhysicalCentre basis o (C₀.descend j.val)
    (∀ j,point j∈closedBall (0:E) r) →
    ∀ (ρ : Measure E) (ν : Measure (DirectionSphere E)) [IsFiniteMeasure ν] (hν : ν univ≤1)
    (m : ℕ→ℝ) {err S Ccap A k w width Bfull Rball : ℝ},
    0≤err→0≤S→1≤Ccap→1≤A→(c/C₀.side)*w≤A→0≤w→2≤Rball→0≤Bfull→
    Bfull≤Rball*C₀.side→width≤w*(2:ℝ)^(-(p:ℝ))→
    (∀ x : E,∀ r', (2:ℝ)^(-(N:ℝ)) ≤ r' → r'≤1→
      (ν.map ((↑):DirectionSphere E→E)) (closedBall x r')≤ENNReal.ofReal (Ccap*r'^S))→
    (∀ j : bCanonicalOccupiedPrefixes leaves p,ENNReal.ofReal ((2:ℝ)^(-m p-err))≤
      ρ (suffixPhysicalCube basis o (C₀.descend j.val)))→
    (∀ l∈Finset.Icc g p,∀ j : bCanonicalOccupiedPrefixes leaves p,
      ρ (suffixPhysicalCube basis o (C₀.descend (j.val.take l)))≤ENNReal.ofReal ((2:ℝ)^(-m l+err)))→
    (∀ j∈Finset.Icc g p,m p-S*(p:ℝ)-(m j-S*(j:ℝ))≤k)→
    ∀ T:ℝ≥0∞,
    T*ν (retainedPhysicalParallelGood Finset.univ Ψ e point a (Bfull/(2:ℝ)^g) width T)ᶜ≤
      1+((Finset.Icc g p).card:ℝ≥0∞)*ENNReal.ofReal ((((2*(Rball+2)+1)^d*(2:ℝ)^(2*err))*(2*Ccap*A^S))*(2:ℝ)^k) := by
  classical
  obtain ⟨c,hc,ε,hε,hεδ,H⟩ := actual_retained_uniform_twoCap_points n hδ hO hB hcB hΨ hflat hSphere hinv hodd r hr
  refine ⟨c,hc,ε,hε,hεδ,?_⟩
  intro e he heε d N p g hgp hp basis o C₀ leaves a
  dsimp only
  intro hPoint ρ ν iν hν m err S Ccap A k w width Bfull Rball herr hS hCcap hA hcw hw hRball hBfull hBfullR hwidth hcap hfine hcoarse hprof T
  let point (l:bCanonicalOccupiedPrefixes leaves p) := e⁻¹ • suffixPhysicalCentre basis o (C₀.descend l.val)
  have heI : e∈Ioo (-δ) δ := ⟨by linarith,heε.trans_le hεδ⟩
  have hcont (l:bCanonicalOccupiedPrefixes leaves p) :
      ContinuousOn (fun u:E=>e•retainedAngular Ψ (e,(u,point l))) {u|‖u‖=1} :=
    retainedAngular_continuousOn_sphere (isOpen_Ioo.prod (hO.prod hB)) hΨ e (point l)
      (fun u hu=>⟨heI,hSphere u hu,hr (hPoint l)⟩)
  have hm (l:bCanonicalOccupiedPrefixes leaves p) : Measurable (fun u : DirectionSphere E=>
      retainedPhysicalB Ψ e point u l) := by
    change Measurable (fun u : DirectionSphere E=>e•retainedAngular Ψ (e,(u,point l)))
    apply Continuous.measurable
    exact (hcont l).comp_continuous continuous_subtype_val
      (fun u=>mem_sphere_zero_iff_norm.mp u.property)
  let F (u:E) (l:bCanonicalOccupiedPrefixes leaves p) :=
    Function.extend ((↑):DirectionSphere E→E) (fun z=>retainedPhysicalB Ψ e point z l) (fun _=>0) u
  have hF (u:DirectionSphere E) (l:bCanonicalOccupiedPrefixes leaves p) :
      F u l=retainedPhysicalB Ψ e point u l := Function.Injective.extend_apply Subtype.coe_injective _ _ u
  have hFm (l:bCanonicalOccupiedPrefixes leaves p) : Measurable (fun u=>F u l) :=
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).measurable_extend (hm l) measurable_const
  have heven (u:DirectionSphere E) (l:bCanonicalOccupiedPrefixes leaves p) :
      retainedPhysicalB Ψ e point (-u) l=retainedPhysicalB Ψ e point u l := by
    unfold retainedPhysicalB
    congr 1
    exact actualRetained_angular_antipodal hO (hSphere u (mem_sphere_zero_iff_norm.mp u.property))
      (hSphere (-u:E) (by simpa using mem_sphere_zero_iff_norm.mp u.property))
      (isOpen_Ioo.prod (hO.prod hB)) hΨ (fun v hv=>⟨heI,hv,hr (hPoint l)⟩)
      (fun v hv hvn=>hodd e heI v hv hvn (point l) (hr (hPoint l)))
  let loc := retainedPhysicalParallelLocal Finset.univ e point a (Bfull/(2:ℝ)^g)
  have hdist (l:bCanonicalOccupiedPrefixes leaves p) :
      dist (C₀.side⁻¹ • (e•point l)) (C₀.side⁻¹ • (e•point a))=
        dist (suffixPhysicalCentre basis o (C₀.descend l.val))
          (suffixPhysicalCentre basis o (C₀.descend a.val))/C₀.side :=
    actual_normalized_class_center_dist basis o C₀ he l.val a.val
  have hlo (l:bCanonicalOccupiedPrefixes leaves p) (hl:l∈loc.erase a) :
      (2:ℝ)^(-(p:ℝ))≤dist (C₀.side⁻¹ • (e•point l)) (C₀.side⁻¹ • (e•point a)) := by
    rw [hdist,Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
    apply (le_div_iff₀ C₀.pos).mpr
    simpa only [div_eq_mul_inv,mul_comm] using actual_class_prefix_center_separation hp basis o C₀ leaves l a (Finset.mem_erase.mp hl).1
  have hhi (l:bCanonicalOccupiedPrefixes leaves p) (hl:l∈loc.erase a) :
      dist (C₀.side⁻¹ • (e•point l)) (C₀.side⁻¹ • (e•point a))≤Rball*(2:ℝ)^(-(g:ℝ)) := by
    have hb := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hl : l∈loc)).2
    dsimp [point] at hb
    simp only [smul_smul e e⁻¹,mul_inv_cancel₀ he.ne',one_smul] at hb
    rw [hdist,Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
    apply (div_le_iff₀ C₀.pos).2
    exact hb.trans (by
      rw [div_eq_mul_inv]
      calc
        _ ≤ (Rball*C₀.side)*((2:ℝ)^g)⁻¹ := mul_le_mul_of_nonneg_right hBfullR (by positivity)
        _ = _ := by ring)
  have hne (l:bCanonicalOccupiedPrefixes leaves p) (hl:l∈loc.erase a) : point l≠point a := by
    intro heq
    have hd := hlo l hl
    rw [heq,dist_self] at hd
    exact (not_le_of_gt (by positivity : 0<(2:ℝ)^(-(p:ℝ)))) hd
  have hEx (l:bCanonicalOccupiedPrefixes leaves p) (hl:l∈loc.erase a) := H e he heε
    (point a) (hPoint a) (point l) (hPoint l) (hne l hl)
  let q (l:bCanonicalOccupiedPrefixes leaves p) := if hl:l∈loc.erase a then Classical.choose (hEx l hl) else 0
  have hactual (l:bCanonicalOccupiedPrefixes leaves p) (hl:l∈loc.erase a) (z:E)
      (hz:‖z‖=1) (hb:‖F z l-F z a‖≤width) :
        dist z (q l)≤(c/C₀.side)*width/dist (C₀.side⁻¹•(e•point l)) (C₀.side⁻¹•(e•point a)) ∨
        dist z (-q l)≤(c/C₀.side)*width/dist (C₀.side⁻¹•(e•point l)) (C₀.side⁻¹•(e•point a)) := by
    let z' : DirectionSphere E := ⟨z,mem_sphere_zero_iff_norm.mpr hz⟩
    have hbb := hb
    change ‖F (z':E) l-F (z':E) a‖≤width at hbb
    rw [hF z' l,hF z' a] at hbb
    have Hq := (Classical.choose_spec (hEx l hl)).2 width z hz hbb
    have hdist' : dist (C₀.side⁻¹•(e•point l)) (C₀.side⁻¹•(e•point a))=
      dist (e•point l) (e•point a)/C₀.side := by
      rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr C₀.pos),
        ←dist_eq_norm,div_eq_inv_mul]
    have hdpos : 0<dist (e•point l) (e•point a) := by
      have hd := hlo l hl
      rw [hdist'] at hd
      have h := (by positivity : 0<(2:ℝ)^(-(p:ℝ))).trans_le hd
      exact (div_pos_iff_of_pos_right C₀.pos).mp h
    have hEq : (c/C₀.side)*width/dist (C₀.side⁻¹•(e•point l)) (C₀.side⁻¹•(e•point a))=
      c*width/dist (e•point l) (e•point a) := by
      rw [hdist']
      field_simp [C₀.pos.ne',hdpos.ne']
    simpa only [q,dif_pos hl,hEq] using Hq
  have hcount (j:ℕ) (hj:j∈Finset.Icc g p) :
      (((loc.filter fun l=>dist (C₀.side⁻¹•(e•point l)) (C₀.side⁻¹•(e•point a))≤
        Rball*(2:ℝ)^(-(j:ℝ)))).card:ℝ)≤
      ((2*(Rball+2)+1)^d*(2:ℝ)^(2*err))*(2:ℝ)^(m p-m j) := by
    have H := actual_class_prefix_ball_count ρ basis o C₀ (Finset.mem_Icc.mp hj).2 hp leaves a (by linarith : 0≤Rball)
      (by positivity : 0<(2:ℝ)^(-m p-err)) (by positivity : 0≤(2:ℝ)^(-m j+err)) hfine (hcoarse j hj)
    have hsub : (loc.filter fun l=>dist (C₀.side⁻¹•(e•point l)) (C₀.side⁻¹•(e•point a))≤Rball*(2:ℝ)^(-(j:ℝ)))⊆
      (Finset.univ.filter fun l=>dist (suffixPhysicalCentre basis o (C₀.descend l.val))
        (suffixPhysicalCentre basis o (C₀.descend a.val))≤Rball*(C₀.side/(2:ℝ)^j)) := by
      intro l hl
      have hh := (Finset.mem_filter.mp hl).2
      rw [hdist,Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast] at hh
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      have H := (div_le_iff₀ C₀.pos).mp hh
      convert H using 1 <;> ring
    refine (show ((loc.filter _).card:ℝ)≤_ from by exact_mod_cast Finset.card_le_card hsub).trans (H.trans_eq ?_)
    rw [div_eq_mul_inv,←Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
    rw [mul_assoc,←Real.rpow_add (by norm_num : (0:ℝ)<2)]
    rw [show -m j+err+ -(-m p-err)=2*err+(m p-m j) by ring,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    ring
  exact retainedPhysicalParallelGood_ambient_markov_scaled Finset.univ Ψ e C₀.side point a (Finset.mem_univ _)
    (by positivity : 0≤Bfull/(2:ℝ)^g) T ν hν F hF heven hFm q m hgp hp hS
    (by positivity) hCcap hA hcw (div_nonneg hc.le C₀.pos.le) hw hRball hwidth hcap hlo hhi hactual hcount hprof

end
end Falconer
