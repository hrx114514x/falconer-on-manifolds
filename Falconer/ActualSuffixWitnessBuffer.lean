import Falconer.SameLawMaskFamily
import Falconer.ActualSuffixPhysicalCellTaylor
import Falconer.RegularActualCells

open Set Metric Filter
open scoped ContDiff ENNReal BigOperators
namespace Falconer
noncomputable section

/-- Every actual nested descriptor at the suffix depth has its
anchor at or above that depth and has length at most half the
coarse-to-suffix change. -/
theorem suffix_actual_descriptor_bounds (A : ℕ→ℝ) {q N a p : ℕ}
    (hq : 0<q) {d : MaskDescriptor} (hd : d∈listedMaskDescriptors A q N a p) :
    d.1≤p ∧ a+2*d.2.1≤p := by
  obtain ⟨b,u,hb,hu,ho,_⟩ := (mem_listedMaskDescriptors_iff A q N a p d).mp hd
  obtain ⟨h₁,h₂,h₃⟩ := descriptor_origin_span hq ho.1
  omega

theorem directionTestScale_le_pow {R σ : ℝ} (hR : 1≤R) (hσ : 0≤σ) (l : ℕ) :
    directionTestScale R σ l≤(2:ℝ)^(l:ℝ) := by
  unfold directionTestScale
  apply max_le
  · exact Real.one_le_rpow (by norm_num) (by positivity)
  · have H : R^(-50*σ)≤1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)
    simpa using mul_le_mul_of_nonneg_left H (by positivity : 0≤(2:ℝ)^(l:ℝ))

theorem suffix_directionTest_buffer_from_drift {R σ c D : ℝ}
    (hR : 1≤R) (hσ : 0≤σ) (hc : 0<c) (hD : 0≤D)
    (a p l : ℕ) (hlen : a+2*l≤p)
    (hsmall : D*(2:ℝ)^(((a:ℝ)-p)/2)<4*c) {distw : ℝ}
    (hdrift : distw≤D*(2:ℝ)^((a:ℝ)-p)) :
    distw < 4*(c/directionTestScale R σ l) := by
  have hd : 0<directionTestScale R σ l := directionTestScale_pos _ _ _
  have H : (2:ℝ)^((a:ℝ)-p+(l:ℝ))≤(2:ℝ)^(((a:ℝ)-p)/2) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : (a:ℝ)+2*l≤p := by exact_mod_cast hlen
    linarith
  have hmul : distw*directionTestScale R σ l<4*c := by
    calc
      _ ≤ D*(2:ℝ)^((a:ℝ)-p)*directionTestScale R σ l := mul_le_mul_of_nonneg_right hdrift hd.le
      _ ≤ D*(2:ℝ)^((a:ℝ)-p)*(2:ℝ)^(l:ℝ) :=
        mul_le_mul_of_nonneg_left (directionTestScale_le_pow hR hσ l) (by positivity)
      _ = D*(2:ℝ)^((a:ℝ)-p+(l:ℝ)) := by rw [Real.rpow_add (by norm_num : (0:ℝ)<2),mul_assoc]
      _ ≤ D*(2:ℝ)^(((a:ℝ)-p)/2) := mul_le_mul_of_nonneg_left H hD
      _ < _ := hsmall
  rw [show 4*(c/directionTestScale R σ l)= (4*c)/directionTestScale R σ l by ring]
  exact (lt_div_iff₀ hd).2 hmul

theorem suffix_actual_anchor_take {d N : ℕ} (A : ℕ→ℝ) {q a p : ℕ} (hq : 0<q)
    {u v : FrostmanCube.GridLeaf d N} (he : u.val.take p=v.val.take p)
    {D : MaskDescriptor} (hd : D∈listedMaskDescriptors A q N a p) :
    u.val.take D.1=v.val.take D.1 := by
  have h := congrArg (List.take D.1) he
  have hle := (suffix_actual_descriptor_bounds A hq hd).1
  simpa only [List.take_take,Nat.min_eq_left hle] using h

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A real witnessed original depth-p product passes every nested
suffix test at index i+1, because the actual stationary parameter
drift fits each descriptor's own buffer and the original anchor
prefix is exactly unchanged. -/
theorem suffix_actual_witness_nested_buffer {d N : ℕ}
    (A : ℕ→ℝ) {q a p t i : ℕ} (hq : 0<q) (hpt : p≤t)
    {R σ c D : ℝ} (hR : 1≤R) (hσ : 0≤σ) (hc : 0<c) (hD : 0≤D)
    (F : FullAnchorTests (MaskDescriptor × List (Fin d→Bool)) E)
    (hRad : ∀ desc z, F.radius (desc,z)=c/directionTestScale R σ desc.2.1)
    {u v : FrostmanCube.GridLeaf d N} (he : u.val.take p=v.val.take p)
    (w w₀ : DirectionSphere E)
    (hdrift : dist w w₀≤D*(2:ℝ)^((a:ℝ)-p))
    (hsmall : D*(2:ℝ)^(((a:ℝ)-p)/2)<4*c)
    (hgood : ∀ desc∈listedMaskDescriptors A q N a t,
      w₀∈F.good i (desc,u.val.take desc.1)) :
    ∀ desc∈listedMaskDescriptors A q N a p,
      w∈F.good (i+1) (desc,v.val.take desc.1) := by
  intro desc hd
  have hparent := listedMaskDescriptors_nested A q N (le_refl a) hpt hd
  have hanchor := suffix_actual_anchor_take A hq he hd
  have hlen := (suffix_actual_descriptor_bounds A hq hd).2
  have hd' := suffix_directionTest_buffer_from_drift hR hσ hc hD a p desc.2.1 hlen hsmall hdrift
  have hg := hgood desc hparent
  rw [hanchor] at hg
  apply F.buffer i (desc,v.val.take desc.1) w w₀ hg
  rwa [hRad]
end
end Falconer
