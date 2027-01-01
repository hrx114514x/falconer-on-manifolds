import Falconer.RenCoreEntropy

/-! Stability of the finite Euclidean ball cover entropy under a specified
spatial or scalar perturbation, without assuming continuity of entropy.
All covering radii remain fixed at δ. -/
namespace Falconer
noncomputable section
open Set Finset
open scoped Pointwise

/-- Each point within H δ coordinatewise of some center has address in
an explicit bounded finite neighborhood. -/
theorem renScalarPerturb_addrBox {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (H : ℕ) (z c : EuclideanSpace ℝ (Fin d))
    (h : ∀ i, |z i-c i| ≤ (H:ℝ)*δ) :
    renBSGAddr δ (fun i => z i) ∈ renCoreAddrBox H (renBSGAddr δ (fun i => c i)) := by
  apply renCoreAddrBox_mem
  intro i
  have hi := renCore_floor_bound δ hδ H (z i) (c i) 0 0 0 0 0 (by simpa using h i)
  simpa [renBSGAddr] using hi

/-- If an actual fixed-radius cover of A is given and each point of B
has a point of A within H δ in every coordinate, B has a fixed-radius
cover of at most the displayed cardinal. -/
theorem renScalarPerturb_cover {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (A B : Set (EuclideanSpace ℝ (Fin d))) (H : ℕ)
    (C : Finset (EuclideanSpace ℝ (Fin d))) (hC : renBSGFiniteBallCover δ A C)
    (h : ∀ z∈B, ∃ x∈A, ∀ i, |z i-x i| ≤ (H:ℝ)*δ) :
    ∃ C' : Finset (EuclideanSpace ℝ (Fin d)), renBSGFiniteBallCover δ B C' ∧
      C'.card ≤ C.card*(2*(H+1)+7)^d*(d+1)^d := by
  classical
  let S := C.biUnion fun c => renCoreAddrBox (H+1) (renBSGAddr δ (fun i => c i))
  have hS : ∀ z∈B, renBSGAddr δ (fun i => z i) ∈ S := by
    intro z hz
    obtain ⟨x,hx,hzx⟩ := h z hz
    obtain ⟨c,hc,hxc⟩ := hC x hx
    apply Finset.mem_biUnion.mpr
    refine ⟨c,hc,renScalarPerturb_addrBox hδ (H+1) z c ?_⟩
    intro i
    calc
      |z i-c i| = |(z i-x i)+(x i-c i)| := by ring_nf
      _ ≤ |z i-x i|+|x i-c i| := abs_add_le _ _
      _ ≤ (H:ℝ)*δ+δ := add_le_add (hzx i) (renBSGEuc_dist_coord x c hxc i)
      _ = (↑(H+1):ℝ)*δ := by push_cast; ring
  have hScard : S.card ≤ C.card * (2*(H+1)+7)^d := by
    calc
      _ ≤ ∑ c ∈ C, (renCoreAddrBox (H+1) (renBSGAddr δ (fun i => c i))).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ C, (2*(H+1)+7)^d := Finset.sum_le_sum fun _ _ => renCoreAddrBox_card _ _
      _ = _ := by simp [Nat.mul_comm]
  obtain ⟨C',hC'card,hC'cv⟩ := renBSGAddr_eucBall_centers hδ B S hS
  exact ⟨C',hC'cv,hC'card.trans (Nat.mul_le_mul_right _ hScard)⟩

theorem renScalarPerturb_coeff {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (M : ℝ)
    (hX : ∀ x∈X,∀ i, |x i| ≤ M)
    (a b : ℝ) (H : ℕ) (hab : |b-a| * M ≤ (H:ℝ)*δ)
    (hC : ∃ C : Finset (EuclideanSpace ℝ (Fin d)), renBSGFiniteBallCover δ (X+a • X) C) :
    renBSGBallNum δ (X+b • X) ≤ renBSGBallNum δ (X+a • X)*(2*(H+1)+7)^d*(d+1)^d := by
  obtain ⟨C,hCcv,hCcard⟩ := renBSGBallNum_attained δ _ hC
  obtain ⟨C',hC'cv,hC'card⟩ := renScalarPerturb_cover hδ (X+a • X) (X+b • X) H C hCcv (by
    intro z hz
    obtain ⟨x,hx,q,hq,rfl⟩ := Set.mem_add.mp hz
    obtain ⟨y,hy,rfl⟩ := Set.mem_smul_set.mp hq
    refine ⟨x+a • y,Set.mem_add.mpr ⟨x,hx,a • y,Set.mem_smul_set.mpr ⟨y,hy,rfl⟩,rfl⟩,?_⟩
    intro i
    change |(x i+b*y i)-(x i+a*y i)| ≤ (H:ℝ)*δ
    rw [show x i+b*y i-(x i+a*y i) = (b-a)*y i by ring, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hX y hy i) (abs_nonneg _)).trans hab)
  exact (renBSGBallNum_le δ _ C' hC'cv).trans (by rwa [hCcard] at hC'card)

end
end Falconer
