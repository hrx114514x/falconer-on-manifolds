import Falconer.SmoothPatchEikonalVelocity
import Mathlib.Analysis.Calculus.MeanValue

open Set Metric Filter
open scoped ContDiff Topology
namespace Falconer
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- A smooth scaled spherical map that equals the identity at scale
zero has a uniform relative chord-error O(|scale|). Unlike a mere
pointwise closeness estimate, this implies quantitative injectivity
and inverse Lipschitz control even for arbitrarily close angles. -/
theorem actual_sphere_map_scale_chord
    (G : ℝ×(E×E)→E) (O U Z : Set E) (hO : IsOpen O) (hU : IsOpen U)
    (hZ : IsCompact Z) (hZU : Z⊆U)
    (hunit : ∀ w:E, ‖w‖=1 → w∈O)
    (ε : ℝ) (hε : 0<ε)
    (hG : ContDiffOn ℝ ∞ G (Ioo (-ε) ε×ˢ(O×ˢU)))
    (hflat : ∀ w:E, ‖w‖=1 → ∀ z∈Z, G (0,(w,z))=w) :
    ∃ L>0, ∀ a∈Icc (-(ε/2)) (ε/2), ∀ z∈Z, ∀ w v:E,
      ‖w‖=1 → ‖v‖=1 →
      ‖(G (a,(w,z))-G (a,(v,z)))-(w-v)‖≤L * |a| * dist w v := by
  let S := sphere (0:E) 1
  let J := Icc (-(ε/2)) (ε/2)
  let A := Ioo (-ε) ε×ˢ(O×ˢU)
  let K := J×ˢ(S×ˢZ)
  let B := fun x : ℝ×(E×E) => fderiv ℝ G x (1,(0,0))
  have hA : IsOpen A := isOpen_Ioo.prod (hO.prod hU)
  have hSO : S⊆O := fun w hw => hunit w (mem_sphere_zero_iff_norm.mp hw)
  have hJA : J⊆Ioo (-ε) ε := fun a ha => ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have hKA : K⊆A := Set.prod_mono hJA (Set.prod_mono hSO hZU)
  have hB : ContDiffOn ℝ ∞ B A := (hG.fderiv_of_isOpen hA (by simp)).clm_apply contDiffOn_const
  obtain ⟨L,hL,HL⟩ := smoothPatch_compact_open_lipschitz K A
    (isCompact_Icc.prod ((isCompact_sphere _ _).prod hZ)) hA hKA B (hB.of_le (by simp))
  refine ⟨L,hL,?_⟩
  intro a ha z hz w v hw hv
  let g := fun t : ℝ => G (t,(w,z))-G (t,(v,z))
  have hzero : (0:ℝ)∈J := ⟨by linarith,by linarith⟩
  have hmem (t:ℝ) (ht:t∈J) (u:E) (hu:‖u‖=1) : (t,(u,z))∈K :=
    ⟨ht,mem_sphere_zero_iff_norm.mpr hu,hz⟩
  have hgder (t:ℝ) (ht:t∈J) : HasDerivAt g (B (t,(w,z))-B (t,(v,z))) t := by
    have hder (u:E) (hu:‖u‖=1) : HasDerivAt (fun t:ℝ=>G (t,(u,z))) (B (t,(u,z))) t := by
      have hg' := ((hG.contDiffAt (hA.mem_nhds (hKA (hmem t ht u hu)))).differentiableAt
        (by simp)).hasFDerivAt
      have hc := (hasDerivAt_id t).prodMk (hasDerivAt_const t (u,z))
      exact hg'.comp_hasDerivAt t hc
    exact (hder w hw).sub (hder v hv)
  have hb (t:ℝ) (ht:t∈J) : ‖B (t,(w,z))-B (t,(v,z))‖≤L*dist w v := by
    have H := HL (t,(w,z)) (hmem t ht w hw) (t,(v,z)) (hmem t ht v hv)
    simpa [dist_eq_norm,Prod.dist_eq] using H
  have H := (convex_Icc (-(ε/2)) (ε/2)).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hgder t ht).differentiableAt) (fun t ht => by rw [(hgder t ht).deriv]; exact hb t ht)
    hzero ha
  rw [show g 0=w-v by dsimp [g]; rw [hflat w hw z hz,hflat v hv z hz]] at H
  change ‖g a-(w-v)‖≤L * |a| * dist w v
  rw [Real.norm_eq_abs,sub_zero] at H
  convert H using 1 <;> ring

theorem actual_sphere_map_scale_chord_on_open
    (G : ℝ×(E×E)→E) (A : Set (ℝ×(E×E))) (hA : IsOpen A) (Z : Set E)
    (hZ : IsCompact Z) (ε : ℝ) (hε : 0<ε)
    (hKA : Icc (-(ε/2)) (ε/2) ×ˢ (sphere (0:E) 1 ×ˢ Z) ⊆ A)
    (hG : ContDiffOn ℝ ∞ G A)
    (hflat : ∀ w:E, ‖w‖=1 → ∀ z∈Z, G (0,(w,z))=w) :
    ∃ L>0, ∀ a∈Icc (-(ε/2)) (ε/2), ∀ z∈Z, ∀ w v:E,
      ‖w‖=1 → ‖v‖=1 →
      ‖(G (a,(w,z))-G (a,(v,z)))-(w-v)‖≤L * |a| * dist w v := by
  let S := sphere (0:E) 1
  let J := Icc (-(ε/2)) (ε/2)
  let K := J×ˢ(S×ˢZ)
  let B := fun x : ℝ×(E×E) => fderiv ℝ G x (1,(0,0))
  have hB : ContDiffOn ℝ ∞ B A := (hG.fderiv_of_isOpen hA (by simp)).clm_apply contDiffOn_const
  obtain ⟨L,hL,HL⟩ := smoothPatch_compact_open_lipschitz K A
    (isCompact_Icc.prod ((isCompact_sphere _ _).prod hZ)) hA hKA B (hB.of_le (by simp))
  refine ⟨L,hL,?_⟩
  intro a ha z hz w v hw hv
  let g := fun t : ℝ => G (t,(w,z))-G (t,(v,z))
  have hzero : (0:ℝ)∈J := ⟨by linarith,by linarith⟩
  have hmem (t:ℝ) (ht:t∈J) (u:E) (hu:‖u‖=1) : (t,(u,z))∈K :=
    ⟨ht,mem_sphere_zero_iff_norm.mpr hu,hz⟩
  have hgder (t:ℝ) (ht:t∈J) : HasDerivAt g (B (t,(w,z))-B (t,(v,z))) t := by
    have hder (u:E) (hu:‖u‖=1) : HasDerivAt (fun t:ℝ=>G (t,(u,z))) (B (t,(u,z))) t := by
      have hg' := ((hG.contDiffAt (hA.mem_nhds (hKA (hmem t ht u hu)))).differentiableAt
        (by simp)).hasFDerivAt
      have hc := (hasDerivAt_id t).prodMk (hasDerivAt_const t (u,z))
      exact hg'.comp_hasDerivAt t hc
    exact (hder w hw).sub (hder v hv)
  have hb (t:ℝ) (ht:t∈J) : ‖B (t,(w,z))-B (t,(v,z))‖≤L*dist w v := by
    have H := HL (t,(w,z)) (hmem t ht w hw) (t,(v,z)) (hmem t ht v hv)
    simpa [dist_eq_norm,Prod.dist_eq] using H
  have H := (convex_Icc (-(ε/2)) (ε/2)).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hgder t ht).differentiableAt) (fun t ht => by rw [(hgder t ht).deriv]; exact hb t ht)
    hzero ha
  rw [show g 0=w-v by dsimp [g]; rw [hflat w hw z hz,hflat v hv z hz]] at H
  change ‖g a-(w-v)‖≤L * |a| * dist w v
  rw [Real.norm_eq_abs,sub_zero] at H
  convert H using 1 <;> ring

/-- Quantitative inverse bound for the actual spherical direction
when the normalized map's relative chord error is small. -/
theorem actual_sphere_map_inverse_of_chord
    {G : E→E} {w v : E} {e : ℝ} (he : e≤1/2)
    (h : ‖(G w-G v)-(w-v)‖≤e*dist w v) :
    dist w v≤2*dist (G w) (G v) := by
  have H : ‖w-v‖≤‖G w-G v‖+‖(G w-G v)-(w-v)‖ := by
    have H := norm_sub_le (G w-G v) ((G w-G v)-(w-v))
    simpa only [sub_sub_cancel] using H
  rw [← dist_eq_norm,← dist_eq_norm] at H
  nlinarith [dist_nonneg (x:=w) (y:=v)]
end
end Falconer
