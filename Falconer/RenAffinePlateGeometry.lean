import Falconer.RenScalarPerturb
import Falconer.RenTubeGeometry

/-! Tube-axis estimates and genuine occupied-cell counting in an affine
normal band. The normal operator is a contraction, as is the orthogonal
normal projection to an affine plane. -/
namespace Falconer
noncomputable section
open Set Finset
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem renPlate_normal_contract (L : V →L[ℝ] W) (hL : ‖L‖ ≤ 1) (x : V) :
    ‖L x‖ ≤ ‖x‖ :=
  (L.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right hL (norm_nonneg x))

theorem renPlate_axisBand (L : V →L[ℝ] W) (hL : ‖L‖ ≤ 1)
    (h b v x : V) (s t r e : ℝ)
    (hx : ‖L (x-h)‖ ≤ r) (hnear : ‖x-(b+s • v)‖ ≤ e) :
    ‖L (b+t • v-h)‖ ≤ r+e+|t-s| *‖L v‖ := by
  have he : b+t • v-h = (x-h)- (x-(b+s • v))+(t-s) • v := by
    rw [sub_smul]
    abel
  rw [he,map_add,map_sub,map_smul]
  have h1 := norm_add_le (L (x-h)-L (x-(b+s • v))) ((t-s) • L v)
  have h2 := norm_sub_le (L (x-h)) (L (x-(b+s • v)))
  have h3 := (renPlate_normal_contract L hL (x-(b+s • v))).trans hnear
  rw [norm_smul,Real.norm_eq_abs] at h1
  linarith

/-- Two actual incident centers in the same affine band restrict the
axis parameters by the reciprocal of the axis's normal length. -/
theorem renPlate_parameter_gap (L : V →L[ℝ] W) (hL : ‖L‖ ≤ 1)
    (h b v x y : V) (s t r e : ℝ)
    (hx : ‖L (x-h)‖ ≤ r) (hy : ‖L (y-h)‖ ≤ r)
    (hnearx : ‖x-(b+s • v)‖ ≤ e) (hneary : ‖y-(b+t • v)‖ ≤ e) :
    |t-s| *‖L v‖ ≤ 2*(r+e) := by
  have hs := renPlate_axisBand L hL h b v x s s r e hx hnearx
  have ht := renPlate_axisBand L hL h b v y t t r e hy hneary
  simp only [sub_self,abs_zero,zero_mul,add_zero] at hs ht
  have he : (t-s) • L v = L (b+t • v-h)-L (b+s • v-h) := by
    rw [← map_sub,← map_smul,sub_smul]
    congr 1
    abel
  have hn := norm_sub_le (L (b+t • v-h)) (L (b+s • v-h))
  rw [← he,norm_smul,Real.norm_eq_abs] at hn
  linarith

/-- One witnessed intersection forces the entire bounded physical tube
into a band of width r+2e+2a, where a=‖L v‖. -/
theorem renPlate_wholeTubeBand (L : V →L[ℝ] W) (hL : ‖L‖ ≤ 1)
    (h b v x y : V) (s t r e : ℝ)
    (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (hx : ‖L (x-h)‖ ≤ r) (hnearx : ‖x-(b+s • v)‖ ≤ e)
    (hneary : ‖y-(b+t • v)‖ ≤ e) :
    ‖L (y-h)‖ ≤ r+2*e+2*‖L v‖ := by
  have ha := renPlate_axisBand L hL h b v x s t r e hx hnearx
  have hgap : |t-s| ≤ 2 := (abs_sub t s).trans (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hgap (norm_nonneg (L v))
  have he : y-h = (b+t • v-h)+(y-(b+t • v)) := by abel
  rw [he,map_add]
  linarith [norm_add_le (L (b+t • v-h)) (L (y-(b+t • v))),
    (renPlate_normal_contract L hL (y-(b+t • v))).trans hneary]

variable {d : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Scalar floor intervals have at most length/δ+2 mesh indices, with
negative coordinates and arbitrary translate handled exactly. -/
theorem renPlate_floorInterval_card {δ : ℝ} (hδ : 0 < δ) (l u : ℝ)
    (hlu : l ≤ u) :
    ((Finset.Icc ⌊l/δ⌋ ⌊u/δ⌋).card:ℝ) ≤ (u-l)/δ+2 := by
  have hh : ⌊l/δ⌋ ≤ ⌊u/δ⌋ := Int.floor_le_floor (div_le_div_of_nonneg_right hlu hδ.le)
  have hcard := Int.card_Icc_of_le ⌊l/δ⌋ ⌊u/δ⌋ (by omega)
  have hc : ((Finset.Icc ⌊l/δ⌋ ⌊u/δ⌋).card:ℝ) =
      (⌊u/δ⌋:ℝ)+1-(⌊l/δ⌋:ℝ) := by exact_mod_cast hcard
  rw [hc,sub_div]
  linarith [Int.floor_le (u/δ),Int.lt_floor_add_one (l/δ)]

/-- Actual occupied addresses near a bounded axis interval. A scalar
mesh bin is enlarged by exactly H+1 cells in coordinate radius; the
lattice address is injective on the labelled centers. -/
theorem renPlate_intervalCells {δ : ℝ} (hδ : 0 < δ) (P : Finset α)
    (x : α → EuclideanSpace ℝ (Fin d))
    (hinj : Set.InjOn (fun p => renBSGAddr δ (fun i => x p i)) (↑P:Set α))
    (b v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ ≤ 1)
    (H : ℕ) (s : α → ℝ) (l u : ℝ) (hlu : l ≤ u)
    (hinterval : ∀ p∈P, l ≤ s p ∧ s p ≤ u)
    (hnear : ∀ p∈P, ‖x p-(b+s p • v)‖ ≤ (H:ℝ)*δ) :
    (P.card:ℝ) ≤ ((2*(H+1)+7:ℕ):ℝ)^d * ((u-l)/δ+2) := by
  classical
  let I := Finset.Icc ⌊l/δ⌋ ⌊u/δ⌋
  let C := I.biUnion fun k =>
    renCoreAddrBox (H+1) (renBSGAddr δ (fun i => (b+((k:ℝ)*δ) • v) i))
  have hmap : ∀ p∈P, renBSGAddr δ (fun i => x p i) ∈ C := by
    intro p hp
    let k := ⌊s p/δ⌋
    have hk : k ∈ I := Finset.mem_Icc.mpr
      ⟨Int.floor_le_floor (div_le_div_of_nonneg_right (hinterval p hp).1 hδ.le),
        Int.floor_le_floor (div_le_div_of_nonneg_right (hinterval p hp).2 hδ.le)⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨k,hk,renScalarPerturb_addrBox hδ (H+1) (x p) (b+((k:ℝ)*δ) • v) ?_⟩
    have hs : |s p-(k:ℝ)*δ| ≤ δ := by
      simpa [k,renTubeMesh,abs_sub_comm,mul_comm] using (ren_tube_mesh_error hδ (s p)).2.2
    have hdiff : x p-(b+((k:ℝ)*δ) • v) =
        (x p-(b+s p • v))+(s p-(k:ℝ)*δ) • v := by
      rw [sub_smul]
      abel
    have hn : ‖x p-(b+((k:ℝ)*δ) • v)‖ ≤ ((H+1:ℕ):ℝ)*δ := by
      rw [hdiff]
      have h1 := norm_add_le (x p-(b+s p • v)) ((s p-(k:ℝ)*δ) • v)
      rw [norm_smul,Real.norm_eq_abs] at h1
      have h2 := mul_le_mul hs hv (norm_nonneg _) hδ.le
      push_cast
      linarith [hnear p hp]
    intro i
    have ht : dist (x p) (b+((k:ℝ)*δ) • v) ≤ ((H+1:ℕ):ℝ)*δ := by simpa [dist_eq_norm] using hn
    exact renBSGEuc_dist_coord _ _ ht i
  have hpc : P.card ≤ C.card := Finset.card_le_card_of_injOn _ hmap hinj
  have hc : C.card ≤ I.card*(2*(H+1)+7)^d := by
    calc
      _ ≤ ∑ k∈I, (renCoreAddrBox (H+1) (renBSGAddr δ
          (fun i => (b+((k:ℝ)*δ) • v) i))).card := Finset.card_biUnion_le
      _ ≤ ∑ _k∈I, (2*(H+1)+7)^d := Finset.sum_le_sum fun _ _ => renCoreAddrBox_card _ _
      _ = _ := by simp [Nat.mul_comm]
  calc
    _ ≤ (I.card:ℝ)*((2*(H+1)+7:ℕ):ℝ)^d := by exact_mod_cast hpc.trans hc
    _ ≤ ((u-l)/δ+2)*((2*(H+1)+7:ℕ):ℝ)^d :=
      mul_le_mul_of_nonneg_right (renPlate_floorInterval_card hδ l u hlu) (by positivity)
    _ = _ := mul_comm _ _

end
end Falconer
