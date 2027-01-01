import Falconer.SmoothPatchIntrinsicChargedAffinePhaseRay
open Set Metric MeasureTheory
open scoped InnerProductSpace ContDiff
namespace Falconer
theorem actual_shared_spray_compact_pair_law
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {G : E→E→L[ℝ] E} {U : Set E} {Exp Log : E×E→E} {S T : Set (E×E)}
    {Ray : ℝ×(E×E)→E×E} {δ : ℝ} {D : E×E→ℝ}
    (hCert : ActualSharedSprayCertificate G U Exp Log S T Ray δ D)
    (hG : ContinuousOn G U) (hLog : ContinuousOn Log T)
    (hT : ball (0:E×E) δ⊆T) (A B : Set E)
    (hA : A⊆ball (0:E) δ) (hB : B⊆ball (0:E) δ) (hdis : Disjoint A B) :
    ContinuousOn D (A×ˢB) ∧ ∀ p∈A×ˢB,0<D p := by
  have hball (p:E×E) (h : p∈ball (0:E×E) δ) : p.1∈ball (0:E) δ ∧ p.2∈ball (0:E) δ := by
    simpa [mem_ball,Prod.dist_eq,Prod.norm_def,max_lt_iff] using h
  have hpair (x y:E) (hx:x∈ball (0:E) δ) (hy:y∈ball (0:E) δ) : (x,y)∈ball (0:E×E) δ := by
    simpa [mem_ball,Prod.dist_eq,Prod.norm_def,max_lt_iff] using And.intro hx hy
  have hbase : MapsTo Prod.fst (ball (0:E×E) δ) U := fun p hp=>hCert.ball_U (hball p hp).1
  have hL := hLog.mono hT
  have hradCont : ContinuousOn (fun p : E×E=>coordinateMetricSpeed G p.1 (Log p)) (ball (0:E×E) δ) := by
    unfold coordinateMetricSpeed
    exact ((((hG.comp continuous_fst.continuousOn hbase).clm_apply hL).inner hL)).sqrt
  have hVs : MapsTo Prod.swap (ball (0:E×E) δ) (ball (0:E×E) δ) :=
    fun p hp=>hpair p.2 p.1 (hball p hp).2 (hball p hp).1
  have hDcont : ContinuousOn D (ball (0:E×E) δ) := by
    apply (hradCont.comp (continuous_snd.prodMk continuous_fst).continuousOn hVs).congr
    exact hCert.actual_dist
  have hsub : A×ˢB⊆ball (0:E×E) δ := fun p hp=>hpair p.1 p.2 (hA hp.1) (hB hp.2)
  refine ⟨hDcont.mono hsub,?_⟩
  intro p hp
  have hn : p.2≠p.1 := fun e=>Set.disjoint_left.mp hdis hp.1 (e ▸ hp.2)
  rw [hCert.actual_dist p (hsub hp)]
  exact (hCert.initial_row p.2 p.1 (hVs (hsub hp)) hn).1
end Falconer
