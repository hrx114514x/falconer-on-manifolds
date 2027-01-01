import Falconer.IntrinsicPathConcat

open Set Metric MeasureTheory ChartedSpace
open scoped Manifold InnerProductSpace Topology
namespace Falconer
variable {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 1 M]
variable {Q : M → E → ℝ}

/-- A quantitative chart collar. The point covered by this collar need not
be the origin of its coordinates. All metric comparisons are explicit. -/
structure IntrinsicMetricCollar (Q : M → E → ℝ) where
  z : M
  R : ℝ
  r : ℝ
  m : ℝ
  B : ℝ
  scale : ℝ
  hr : 0 < r
  hsmall : 3*r < R
  hm : 0 < m
  hB : 0 < B
  hs : 0 < scale
  hR : closedBall (0:E) R ⊆ (chartAt E z).target
  G : E → E →L[ℝ] E
  hG : ContinuousOn G (closedBall (0:E) R)
  hb : ∀ u ∈ closedBall (0:E) R, ∀ v,
    m*‖v‖ ≤ coordinateMetricSpeed G u v ∧ coordinateMetricSpeed G u v ≤ B*‖v‖
  hpull : ∀ u ∈ closedBall (0:E) R, ∀ v : E,
    ⟪G u v,v⟫_ℝ = scale^2 * Q ((chartAt E z).symm u)
      (mfderivWithin 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) z).symm
        (range (𝓘(ℝ,E))) u v)

namespace IntrinsicMetricCollar
variable (C : IntrinsicMetricCollar Q)
def carrier : Set M := (chartAt E C.z).symm '' ball (0:E) C.r

theorem r_lt_R : C.r < C.R := by linarith [C.hr,C.hsmall]

theorem isOpen_carrier : IsOpen C.carrier := by
  exact (chartAt E C.z).isOpen_image_symm_of_subset_target isOpen_ball
    ((ball_subset_closedBall.trans (closedBall_subset_closedBall C.r_lt_R.le)).trans C.hR)

theorem path_of_closed {u v : E} (hu : u ∈ closedBall (0:E) C.r)
    (hv : v ∈ closedBall (0:E) C.r) :
    Nonempty (IntrinsicPiecewisePath Q ((chartAt E C.z).symm u) ((chartAt E C.z).symm v)) := by
  let γ : ℝ → E := fun t ↦ u + t • (v-u)
  have hg : ContDiff ℝ 1 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hmap : MapsTo γ (Icc (0:ℝ) 1) (closedBall (0:E) C.R) := by
    intro t ht
    have hh := convex_closedBall (0:E) C.R
      (closedBall_subset_closedBall C.r_lt_R.le hu)
      (closedBall_subset_closedBall C.r_lt_R.le hv)
      (show 0 ≤ 1-t by linarith [ht.2]) ht.1 (show 1-t+t=1 by ring)
    change γ t ∈ _
    convert hh using 1 <;> simp [γ,sub_smul,smul_sub] <;> abel
  obtain ⟨P,_⟩ := lift_smooth_coordinate_path (Q := Q) (z := C.z) C.hs C.hR C.hG
    C.hpull hmap (fun t _ ↦ hg.contDiffAt)
  exact ⟨by simpa [γ] using P⟩

theorem path_of_mem {x y : M} (hx : x ∈ C.carrier) (hy : y ∈ C.carrier) :
    Nonempty (IntrinsicPiecewisePath Q x y) := by
  rcases hx with ⟨u,hu,rfl⟩
  rcases hy with ⟨v,hv,rfl⟩
  exact C.path_of_closed (ball_subset_closedBall hu) (ball_subset_closedBall hv)

end IntrinsicMetricCollar

/-- A covering by chart collars turns connectedness into piecewise smooth
path connectedness without invoking an ambient metric on the manifold. -/
theorem intrinsic_paths_of_collar_cover [PreconnectedSpace M]
    (hzero : ∀ p, Q p 0 = 0)
    (heven : ∀ p v, Q p (-v) = Q p v)
    (hhom : ∀ p v, Q p ((2:ℝ) • v) = 4 * Q p v)
    (hcover : ∀ x : M, ∃ C : IntrinsicMetricCollar Q, x ∈ C.carrier) :
    ∀ x y : M, Nonempty (IntrinsicPiecewisePath Q x y) := by
  intro x
  let S : Set M := {y | Nonempty (IntrinsicPiecewisePath Q x y)}
  have ho : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨C,hC⟩ := hcover y
    have ⟨P⟩ := hy
    apply Filter.mem_of_superset (C.isOpen_carrier.mem_nhds hC)
    intro w hw
    obtain ⟨R⟩ := C.path_of_mem hC hw
    exact ⟨P.join R hhom⟩
  have hc : IsClosed S := by
    rw [← isOpen_compl_iff]
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨C,hC⟩ := hcover y
    apply Filter.mem_of_superset (C.isOpen_carrier.mem_nhds hC)
    intro w hw hw'
    obtain ⟨P⟩ := hw'
    obtain ⟨R⟩ := C.path_of_mem hw hC
    exact hy ⟨P.join R hhom⟩
  have hS : S = univ := IsClopen.eq_univ ⟨hc,ho⟩ ⟨x,⟨IntrinsicPiecewisePath.constant x (hzero x)⟩⟩
  intro y
  change y ∈ S
  rw [hS]
  exact mem_univ y


theorem intrinsicPathInfimum_scaled {x y : M} {s : ℝ} (hs : 0 < s)
    (h : Nonempty (IntrinsicPiecewisePath Q x y)) :
    sInf ((fun P : IntrinsicPiecewisePath Q x y => s * P.length) '' univ) =
      s * intrinsicPathInfimum Q x y := by
  let L := (fun P : IntrinsicPiecewisePath Q x y => P.length) '' univ
  have hne : L.Nonempty := by obtain ⟨P⟩ := h; exact ⟨_,P,mem_univ _,rfl⟩
  have hb : BddBelow L := ⟨0,by rintro _ ⟨P,_,rfl⟩; exact P.length_nonneg⟩
  have H := (OrderIso.mulLeft₀ s hs).map_csInf' hne hb
  change s * sInf L = sInf ((fun t : ℝ => s*t) '' L) at H
  simpa only [L,Set.image_image,Function.comp_def,intrinsicPathInfimum] using H.symm

namespace IntrinsicMetricCollar
variable (C : IntrinsicMetricCollar Q)

theorem compare {u v : E} (hu : u ∈ closedBall (0:E) C.r)
    (hv : v ∈ closedBall (0:E) C.r) :
    C.m*‖v-u‖ ≤ C.scale * intrinsicPathInfimum Q ((chartAt E C.z).symm u) ((chartAt E C.z).symm v) ∧
      C.scale * intrinsicPathInfimum Q ((chartAt E C.z).symm u) ((chartAt E C.z).symm v) ≤ C.B*‖v-u‖ := by
  have H := intrinsic_local_length_compare C.hr.le C.hsmall C.hm.le C.hs C.hR
    C.hG C.hb C.hpull hu hv
  dsimp only at H
  rwa [intrinsicPathInfimum_scaled C.hs (C.path_of_closed hu hv)] at H

theorem exit {x y : M} (hx : x ∈ C.carrier)
    (hy : y ∉ (chartAt E C.z).symm '' closedBall (0:E) C.r)
    (hpath : Nonempty (IntrinsicPiecewisePath Q x y)) :
    C.m*(C.r-‖chartAt E C.z x‖) ≤ C.scale * intrinsicPathInfimum Q x y := by
  have hsub : closedBall (0:E) C.r ⊆ closedBall (0:E) C.R :=
    closedBall_subset_closedBall C.r_lt_R.le
  rw [← intrinsicPathInfimum_scaled C.hs hpath]
  apply le_csInf
  · obtain ⟨P⟩ := hpath
    exact ⟨_,P,mem_univ _,rfl⟩
  · rintro _ ⟨P,_,rfl⟩
    exact P.exit_length_le C.hm.le C.hs.le (hsub.trans C.hR) (C.hG.mono hsub)
      (fun u hu v => (C.hb u (hsub hu) v).1) (fun u hu => C.hpull u (hsub hu))
      hx le_rfl hy

theorem sep {x y : M} (hx : x ∈ C.carrier)
    (hpath : Nonempty (IntrinsicPiecewisePath Q x y))
    (hd : intrinsicPathInfimum Q x y = 0) : x = y := by
  rcases hx with ⟨u,hu,rfl⟩
  by_cases hy : y ∈ (chartAt E C.z).symm '' closedBall (0:E) C.r
  · rcases hy with ⟨v,hv,rfl⟩
    have H := (C.compare (ball_subset_closedBall hu) hv).1
    rw [hd,mul_zero] at H
    have hn : ‖v-u‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right H C.hm) (norm_nonneg _)
    have he : v = u := sub_eq_zero.mp (norm_eq_zero.mp hn)
    rw [he]
  · have H := C.exit (x := (chartAt E C.z).symm u) ⟨u,hu,rfl⟩ hy hpath
    rw [hd,mul_zero,(chartAt E C.z).right_inv (C.hR (closedBall_subset_closedBall C.r_lt_R.le
      (ball_subset_closedBall hu)))] at H
    have hpos : 0 < C.r-‖u‖ := sub_pos.mpr (by simpa using hu)
    exact False.elim ((not_lt_of_ge H) (mul_pos C.hm hpos))

end IntrinsicMetricCollar


theorem intrinsic_open_iff_of_collar_cover
    (hcover : ∀ x : M, ∃ C : IntrinsicMetricCollar Q, x ∈ C.carrier)
    (hpaths : ∀ x y : M, Nonempty (IntrinsicPiecewisePath Q x y)) (s : Set M) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0,
      ∀ y, intrinsicPathInfimum Q x y < ε → y ∈ s := by
  constructor
  · intro h x hx
    obtain ⟨C,hC⟩ := hcover x
    rcases hC with ⟨u,hu,rfl⟩
    have htarget := C.hR (closedBall_subset_closedBall C.r_lt_R.le (ball_subset_closedBall hu))
    let V := (chartAt E C.z).target ∩ (chartAt E C.z).symm ⁻¹' s
    obtain ⟨δ,hδ,hV⟩ := Metric.isOpen_iff.mp
      ((chartAt E C.z).isOpen_inter_preimage_symm h) u ⟨htarget,hx⟩
    have hmargin : 0 < C.r-‖u‖ := sub_pos.mpr (by simpa using hu)
    let a := min δ (C.r-‖u‖)
    have ha : 0 < a := lt_min hδ hmargin
    refine ⟨C.m*a/C.scale,div_pos (mul_pos C.hm ha) C.hs,?_⟩
    intro y hy
    have hstrict : C.scale * intrinsicPathInfimum Q ((chartAt E C.z).symm u) y < C.m*a := by
      have h' := (lt_div_iff₀ C.hs).mp hy
      linarith
    by_cases hyc : y ∈ (chartAt E C.z).symm '' closedBall (0:E) C.r
    · rcases hyc with ⟨v,hv,rfl⟩
      have hb := (C.compare (ball_subset_closedBall hu) hv).1
      have hlt : ‖v-u‖ < a := (mul_lt_mul_left C.hm).mp (hb.trans_lt hstrict)
      have hv' : v ∈ ball u δ := by
        rw [mem_ball,dist_eq_norm]
        exact hlt.trans_le (min_le_left _ _)
      exact (hV hv').2
    · have hb := C.exit ⟨u,hu,rfl⟩ hyc (hpaths _ _)
      rw [(chartAt E C.z).right_inv htarget] at hb
      have hcontra := (mul_le_mul_of_nonneg_left (min_le_right δ (C.r-‖u‖)) C.hm.le).trans hb
      exact False.elim ((not_lt_of_ge hcontra) hstrict)
  · intro h
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨ε,hε,hεx⟩ := h x hx
    obtain ⟨C,hC⟩ := hcover x
    rcases hC with ⟨u,hu,rfl⟩
    let δ := ε*C.scale/C.B
    have hδ : 0 < δ := div_pos (mul_pos hε C.hs) C.hB
    let W := ball (0:E) C.r ∩ ball u δ
    have hW : IsOpen W := isOpen_ball.inter isOpen_ball
    have hsub : W ⊆ (chartAt E C.z).target :=
      inter_subset_left.trans (ball_subset_closedBall.trans
        ((closedBall_subset_closedBall C.r_lt_R.le).trans C.hR))
    have hw : u ∈ W := ⟨hu,mem_ball_self hδ⟩
    apply Filter.mem_of_superset
      (((chartAt E C.z).isOpen_image_symm_of_subset_target hW hsub).mem_nhds ⟨u,hw,rfl⟩)
    rintro y ⟨v,hv,rfl⟩
    apply hεx
    have H := (C.compare (ball_subset_closedBall hu) (ball_subset_closedBall hv.1)).2
    have hv' : ‖v-u‖ < δ := by simpa [dist_eq_norm] using hv.2
    have hh : C.B*‖v-u‖ < ε*C.scale := by
      have h' := (lt_div_iff₀ C.hB).mp hv'
      linarith
    have h' := H.trans_lt hh
    exact (mul_lt_mul_left C.hs).mp (by simpa [mul_comm C.scale ε] using h')

/-- The intrinsic metric induces the original topology under a cover of
explicit local metric collars and connectedness. No metric space
structure on the original manifold was assumed. -/
noncomputable def intrinsicMetricSpace_of_collar_cover [PreconnectedSpace M]
    (hzero : ∀ p, Q p 0 = 0)
    (heven : ∀ p v, Q p (-v) = Q p v)
    (hhom : ∀ p v, Q p ((2:ℝ) • v) = 4 * Q p v)
    (hcover : ∀ x : M, ∃ C : IntrinsicMetricCollar Q, x ∈ C.carrier) :
    MetricSpace M :=
  let hpaths := intrinsic_paths_of_collar_cover hzero heven hhom hcover
  intrinsicPathMetricSpace hzero heven hhom hpaths
    (intrinsic_open_iff_of_collar_cover hcover hpaths)
    (fun x y hd => by
      obtain ⟨C,hC⟩ := hcover x
      exact C.sep hC (hpaths x y) hd)


/-- With the constructed metric, each chosen collar is a bi-Lipschitz
coordinate patch, so the chart dimension transfer no longer needs a
separate metric compatibility hypothesis. -/
theorem intrinsicMetricSpace_of_collar_cover_dimH [PreconnectedSpace M]
    (hzero : ∀ p, Q p 0 = 0)
    (heven : ∀ p v, Q p (-v) = Q p v)
    (hhom : ∀ p v, Q p ((2:ℝ) • v) = 4 * Q p v)
    (hcover : ∀ x : M, ∃ C : IntrinsicMetricCollar Q, x ∈ C.carrier)
    (C : IntrinsicMetricCollar Q) (S : Set E) (hS : S ⊆ closedBall (0:E) C.r) :
    letI : MetricSpace M := intrinsicMetricSpace_of_collar_cover hzero heven hhom hcover
    dimH ((chartAt E C.z).symm '' S) = dimH S := by
  letI : MetricSpace M := intrinsicMetricSpace_of_collar_cover hzero heven hhom hcover
  have hdist (x y : M) : dist x y = intrinsicPathInfimum Q x y := rfl
  apply dimH_image_eq_of_chart (K := Real.toNNReal (C.B/C.scale))
    (L := Real.toNNReal (C.scale/C.m)) (g := chartAt E C.z)
  · apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [Real.coe_toNNReal _ (div_nonneg C.hB.le C.hs.le),dist_comm u v,dist_eq_norm,hdist]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ C.hs).mpr
    simpa only [mul_comm (intrinsicPathInfimum Q _ _) C.scale] using
      (C.compare (hS hu) (hS hv)).2
  · apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    rw [Real.coe_toNNReal _ (div_nonneg C.hs.le C.hm.le),
      (chartAt E C.z).right_inv (C.hR (closedBall_subset_closedBall C.r_lt_R.le (hS hu))),
      (chartAt E C.z).right_inv (C.hR (closedBall_subset_closedBall C.r_lt_R.le (hS hv))),
      dist_comm u v,dist_eq_norm,hdist,div_mul_eq_mul_div]
    apply (le_div_iff₀ C.hm).mpr
    simpa [mul_comm] using (C.compare (hS hu) (hS hv)).1
  · exact fun u hu => (chartAt E C.z).right_inv (C.hR (closedBall_subset_closedBall C.r_lt_R.le (hS hu)))

end Falconer

#print axioms Falconer.intrinsic_paths_of_collar_cover
#print axioms Falconer.IntrinsicMetricCollar.compare
#print axioms Falconer.IntrinsicMetricCollar.exit
#print axioms Falconer.IntrinsicMetricCollar.sep
#print axioms Falconer.intrinsic_open_iff_of_collar_cover
#print axioms Falconer.intrinsicMetricSpace_of_collar_cover
#print axioms Falconer.intrinsicMetricSpace_of_collar_cover_dimH
