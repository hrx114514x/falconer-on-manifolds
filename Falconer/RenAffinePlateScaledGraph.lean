import Falconer.RenActualBushGeometry
import Falconer.RenAffinePlateSum

/-! The actual tagged rounded graph family admits a common bounded
Hilbert-axis normalization. Scaling centres and address width together
preserves injectivity, including for a translated grid. -/
namespace Falconer
namespace RenGraphNetTube
noncomputable section
variable {d : ℕ}

def scaledPoint (o : Fin d → ℝ) (δ D : ℝ) (p : Fin d → ℤ) :
    EuclideanSpace ℝ (Fin d) :=
  renBSGToEuc (fun i => gridPoint o δ p i / D)

def scaledBase (δ D : ℝ) (T : RenGraphNetTube d) : EuclideanSpace ℝ (Fin d) :=
  renBSGToEuc (fun i => T.it δ i / D)

def boundedAxis (δ : ℝ) (T : RenGraphNetTube d) : EuclideanSpace ℝ (Fin d) :=
  renBSGToEuc (fun i => T.sl δ i / (2*((d:ℝ)+1)))

/-- A simple dimension polynomial norm conversion; it avoids choosing
a square-root normalization and works in every finite dimension. -/
theorem euclidean_norm_le_coord (z : EuclideanSpace ℝ (Fin d)) {e : ℝ}
    (he : 0≤e) (hz : ∀ i, |z i|≤e) :
    ‖z‖≤((d:ℝ)+1)*e := by
  have hsq : ‖z‖^2 ≤ (d:ℝ)*e^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _i : Fin d, e^2 := Finset.sum_le_sum (fun i _ => by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _)
      _ = _ := by simp [nsmul_eq_mul]
  have hd : (d:ℝ)≤((d:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) d]
  have hp : (d:ℝ)*e^2≤(((d:ℝ)+1)*e)^2 := by
    calc
      _ ≤ ((d:ℝ)+1)^2*e^2 := mul_le_mul_of_nonneg_right hd (sq_nonneg e)
      _ = _ := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hsq.trans hp)

theorem boundedAxis_norm (δ : ℝ) (T : RenGraphNetTube d)
    (hsl : ∀ i, |T.sl δ i|≤2) :
    ‖boundedAxis δ T‖≤1 := by
  let M : ℝ := (d:ℝ)+1
  have hM : 0<M := by positivity
  have hcoord (i : Fin d) : |(boundedAxis δ T) i|≤M⁻¹ := by
    change |T.sl δ i/(2*M)|≤M⁻¹
    rw [abs_div,abs_of_pos (by positivity : 0<2*M)]
    calc
      _ ≤ 2/(2*M) := div_le_div_of_nonneg_right (hsl i) (by positivity)
      _ = _ := by field_simp
  have hn := euclidean_norm_le_coord (boundedAxis δ T) (by positivity : 0≤M⁻¹) hcoord
  exact hn.trans_eq (by change M*M⁻¹=1; field_simp)

/-- Same occupied grid addresses before/after the common scale, up to
a fixed integer translate. No new multiplicities or labels appear. -/
theorem scaledPoint_addr (o : Fin d → ℝ) (δ D : ℝ) (hδ : 0<δ) (hD : 0<D)
    (p : Fin d → ℤ) :
    renBSGAddr (δ/D) (fun i => scaledPoint o δ D p i) =
      fun i => ⌊o i/δ⌋+p i := by
  funext i
  change ⌊(gridPoint o δ p i / D)/(δ/D)⌋ = ⌊o i/δ⌋+p i
  rw [show (gridPoint o δ p i / D)/(δ/D) = o i/δ+(p i:ℝ) by
     unfold gridPoint
     field_simp [hδ.ne',hD.ne'] <;> ring,Int.floor_add_intCast]

theorem scaledPoint_addr_injective (o : Fin d → ℝ) (δ D : ℝ) (hδ : 0<δ) (hD : 0<D) :
    Function.Injective (fun p : Fin d → ℤ => renBSGAddr (δ/D)
      (fun i => scaledPoint o δ D p i)) := by
  intro p q h
  change renBSGAddr (δ/D) (fun i => scaledPoint o δ D p i) =
    renBSGAddr (δ/D) (fun i => scaledPoint o δ D q i) at h
  rw [scaledPoint_addr o δ D hδ hD p,scaledPoint_addr o δ D hδ hD q] at h
  funext i
  exact add_left_cancel (congrFun h i)

/-- A true original graph hit furnishes a bounded Hilbert-axis
witness for the same labelled edge after uniform normalization. -/
theorem scaledPoint_hit_axis (o : Fin d → ℝ) (δ D C B : ℝ) (H : ℕ)
    (hδ : 0<δ) (hD : 0<D) (hC : 0≤C)
    (hScale : 2*((d:ℝ)+1)*B≤D)
    (hH : ((d:ℝ)+1)*C≤H)
    (T : RenGraphNetTube d) (p : Fin d → ℤ)
    (hBound : |gridPoint o δ p T.chart|≤B)
    (hHit : T.hit δ (C*δ) (gridPoint o δ p)) :
    ∃ s : ℝ, |s|≤1 ∧
      ‖scaledPoint o δ D p-(scaledBase δ D T+s • boundedAxis δ T)‖≤(H:ℝ)*(δ/D) := by
  let M : ℝ := (d:ℝ)+1
  have hM : 0<M := by positivity
  let s := 2*M*gridPoint o δ p T.chart/D
  refine ⟨s,?_,?_⟩
  · dsimp [s]
    rw [abs_div,abs_of_pos hD,abs_mul,abs_of_pos (by positivity : 0<2*M),
      div_le_iff₀ hD,one_mul]
    exact (mul_le_mul_of_nonneg_left hBound (by positivity)).trans hScale
  · let z := scaledPoint o δ D p-(scaledBase δ D T+s • boundedAxis δ T)
    have hz (i) : |z i|≤C*δ/D := by
      change |gridPoint o δ p i / D-(T.it δ i/D+s*(T.sl δ i/(2*M)))|≤C*δ/D
      rw [show gridPoint o δ p i / D-(T.it δ i/D+s*(T.sl δ i/(2*M))) =
        (gridPoint o δ p i-(T.sl δ i*gridPoint o δ p T.chart+T.it δ i))/D by
          dsimp [s]
          field_simp [hM.ne',hD.ne'] <;> ring,
        abs_div,abs_of_pos hD]
      exact div_le_div_of_nonneg_right (hHit i) hD.le
    calc
      _ ≤ M*(C*δ/D) := euclidean_norm_le_coord z (by positivity) hz
      _ = (M*C)*(δ/D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hH (by positivity)

/-- A single exact incidence relation on original integer labels now
has the bounded-axis and address hypotheses of the affine-plate lemmas. -/
theorem scaledPoint_graph_family (P : Finset (Fin d → ℤ)) (T : Finset (RenGraphNetTube d))
    (E : Finset ((Fin d → ℤ) × RenGraphNetTube d))
    (o : Fin d → ℝ) (δ D C B : ℝ) (H : ℕ)
    (hδ : 0<δ) (hD : 0<D) (hC : 0≤C)
    (hScale : 2*((d:ℝ)+1)*B≤D) (hH : ((d:ℝ)+1)*C≤H)
    (hBound : ∀ p∈P,∀ i, |gridPoint o δ p i|≤B)
    (hSl : ∀ t∈T,∀ i, |t.sl δ i|≤2)
    (hHit : ∀ t∈T,∀ p∈P, (p,t)∈E → t.hit δ (C*δ) (gridPoint o δ p)) :
    Set.InjOn (fun p => renBSGAddr (δ/D) (fun i => scaledPoint o δ D p i)) (↑P:Set (Fin d → ℤ)) ∧
    (∀ t∈T,‖boundedAxis δ t‖≤1) ∧
    ∀ t∈T,∀ p∈P, (p,t)∈E → ∃ s : ℝ, |s|≤1 ∧
      ‖scaledPoint o δ D p-(scaledBase δ D t+s • boundedAxis δ t)‖≤(H:ℝ)*(δ/D) :=
  ⟨(scaledPoint_addr_injective o δ D hδ hD).injOn,
    fun t ht => boundedAxis_norm δ t (hSl t ht),
    fun t ht p hp hpt => scaledPoint_hit_axis o δ D C B H hδ hD hC hScale hH t p
      (hBound p hp t.chart) (hHit t ht p hp hpt)⟩

/-- A common scale chosen dyadic keeps the new resolution exactly
dyadic and the incidence labels unchanged. -/
theorem scaledPoint_dyadic (N J : ℕ) :
    (2:ℝ)^(-(N:ℝ))/(2:ℝ)^J=(2:ℝ)^(-((N+J:ℕ):ℝ)) := by
  rw [← Real.rpow_natCast (2:ℝ) J,← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
  congr 1
  push_cast
  ring

end
end RenGraphNetTube

noncomputable section
open Set
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Uniform scaling preserves the exact bounded-axis tube band test.
The physical tube and affine band radii are multiplied by D together;
the unit-axis requirement is needed only in the rescaled theorem. -/
theorem renPlateTubeInside_scale_iff {d : ℕ}
    (D : ℝ) (hD : 0<D) (b v h : EuclideanSpace ℝ (Fin d))
    (e w : ℝ) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] W) :
    renPlateTubeInside b v e L h w ↔
      renPlateTubeInside (D • b) (D • v) (D*e) L (D • h) (D*w) := by
  have he (z : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
      D • z-(D • b+s • (D • v))=D • (z-(b+s • v)) := by
    rw [smul_sub,smul_add,show s • (D • v)=D • (s • v) by rw [smul_smul,smul_smul,mul_comm]]
  have hnorm (z : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
      ‖D • z-(D • b+s • (D • v))‖=D*‖z-(b+s • v)‖ := by
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hD]
  have hband (z : EuclideanSpace ℝ (Fin d)) :
      ‖L (D • z-D • h)‖=D*‖L (z-h)‖ := by
    rw [← smul_sub,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hD]
  constructor
  · intro hh y hy
    obtain ⟨s,hs,hnear⟩ := hy
    let z := D⁻¹ • y
    have hyz : D • z=y := by simp [z,smul_smul,mul_inv_cancel₀ hD.ne']
    rw [← hyz,hnorm] at hnear
    have hz := hh z ⟨s,hs,(mul_le_mul_left hD).mp hnear⟩
    rw [← hyz,hband]
    exact mul_le_mul_of_nonneg_left hz hD.le
  · intro hh z hz
    obtain ⟨s,hs,hnear⟩ := hz
    have hy : ‖D • z-(D • b+s • (D • v))‖≤D*e := by
      rw [hnorm]
      exact mul_le_mul_of_nonneg_left hnear hD.le
    have hb := hh (D • z) ⟨s,hs,hy⟩
    rw [hband] at hb
    exact (mul_le_mul_left hD).mp hb

/-- The finite family is the very same T of tagged graph labels;
the whole-tube band count is exactly equal under common scaling.
It is not an image that could merge two original labels. -/
theorem renPlateTubeBand_scale_eq {d : ℕ} {β : Type*} [DecidableEq β]
    (T : Finset β) (D : ℝ) (hD : 0<D)
    (b v : β → EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d))
    (e w : ℝ) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] W) :
    renPlateTubeBand T b v e L h w =
      renPlateTubeBand T (fun t => D • b t) (fun t => D • v t)
        (D*e) L (D • h) (D*w) := by
  classical
  ext t
  simp only [renPlateTubeBand,Finset.mem_filter]
  exact and_congr_right fun _ => renPlateTubeInside_scale_iff D hD (b t) (v t) h e w L

/-- The actual original-E neighbour sets are equal in the same tagged
labels under affine-band and point rescaling. -/
theorem renPlateNeighbours_scale_eq {d : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (E : Finset (α × β)) (t : β) (D : ℝ) (hD : 0<D)
    (x : α → EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d))
    (r : ℝ) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] W) :
    renPlateNeighbours P E t x L h r =
      renPlateNeighbours P E t (fun p => D • x p) L (D • h) (D*r) := by
  classical
  ext p
  simp only [renPlateNeighbours,Finset.mem_filter]
  rw [← smul_sub,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hD,
    mul_le_mul_left hD]

end
end Falconer
