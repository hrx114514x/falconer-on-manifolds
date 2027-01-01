import Falconer.RenActualGraphPlateTests
import Falconer.RenActualPointCells

/-! Same-scale actual graph preparation from the original two finite
sample draws. The spatial set is exactly its occupied integer cells,
and every local tube family is the same selected graph point bush. -/
namespace Falconer
noncomputable section
open Classical Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators

variable {d : ℕ}
local notation "H" => RenGraphSampleSpace d

def renGraphRichConstant (d : ℕ) (C q : ℝ) : ℝ := 16*C*(2*(d:ℝ))^q
def renGraphCapConstant (d : ℕ) (C q : ℝ) : ℝ :=
  32*C^2*(2*(d:ℝ))^q*(2*(d:ℝ)+1)^q
def renGraphPlaneConstant (d : ℕ) (C q κ : ℝ) : ℝ :=
  16*C^2*(2*(d:ℝ))^q*(1+2*(2*(d:ℝ)))^κ

/-- Actual finite sampled spatial cells, canonical graph tubes, and
the same selected relation required by the straight incidence theorem.
No new point, direction, tube multiplicity or relative test premise is
introduced after the original sample draw. -/
theorem ren_actual_graph_geometry_of_point_draw {n p : ℕ} (hn : 0 < n) (hd : 0 < d)
    (b : OrthonormalBasis (Fin d) ℝ H) (o : Fin d → ℝ)
    (α : Measure H) (G : Finset H) (m M : ℕ)
    {δ Cwidth R u s q κ C : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hWidth : 0 ≤ Cwidth) (hR : R ≤ 1) (hC : 0 < C)
    (hs : 0 ≤ s) (hq : 0 ≤ q) (hκ : 0 ≤ κ)
    (hn' : (n:ℝ) ≤ 2*δ^(-q)) (hp' : (p:ℝ) ≤ 2*δ^(-s))
    (l : Fin n → H) (x : Fin p → H)
    (hl : ∀ i, l i ∈ renBadDirections α G m (Cwidth*δ) (ENNReal.ofReal (δ^u)) ∩ sphere (0:H) 1)
    (hx : ∀ i, x i ∈ renRichRegion
      (renBadSelectedRelation α G m (Cwidth*δ) (ENNReal.ofReal (δ^u))) l (δ^u)
      ∩ closedBall (0:H) R)
    (hball : ∀ v ∈ closedBall (0:H) R, ∀ r ≥ δ,
      (renSampleOccupancy (closedBall v r) x:ℝ) ≤ C*δ^(-4*u)*(p:ℝ)*r^s)
    (hcap : ∀ v ∈ sphere (0:H) 1, ∀ r ≥ δ,
      (renSampleOccupancy (sphere (0:H) 1 ∩ closedBall v r) l:ℝ) ≤ C*δ^(-4*u)*(n:ℝ)*r^q)
    (hplane : ∀ W : Submodule ℝ H, Module.finrank ℝ W = M → ∀ r ≥ δ,
      (renSampleOccupancy (sphere (0:H) 1 ∩ {y | ‖y-renProjection W y‖ ≤ r}) l : ℝ)
        ≤ C*δ^(-4*u)*(n:ℝ)*r^κ) :
    let P := renSampleCells b o δ x
    ∃ (S : Finset (RenGraphNetTube d)) (E : Finset ((Fin d → ℤ) × RenGraphNetTube d)),
      (p:ℝ) ≤ P.card*(2*C*(d:ℝ)^s*δ^(-4*u)) ∧
      (∀ v : H, ∀ r ≥ δ,
        ((renSampleCells_ball b o δ x v r).card:ℝ) ≤
          2*C^2*(d:ℝ)^s*(2+2*(d:ℝ))^s*δ^(-8*u)*P.card*r^s) ∧
      S.card ≤ n*m ∧
      (∀ t ∈ S, t.canonical ∧ ∀ j, |t.sl δ j| ≤ 2) ∧
      (∀ z ∈ E, z.1 ∈ P ∧ z.2 ∈ S ∧
        z.2.hit δ ((2*Cwidth+5)*δ) (RenGraphNetTube.gridPoint o δ z.1)) ∧
      (∀ p₀ ∈ P,
        let F := RenGraphNetTube.pointBush S E p₀
        (n:ℝ)*δ^(5*u)/(renGraphRichConstant d C q) ≤ F.card ∧
        (∀ v ∈ sphere (0:H) 1, ∀ r ≥ δ,
          (((F.filter (fun t => dist (t.physicalAxis b δ) v ≤ r)).card:ℝ)) ≤
            renGraphCapConstant d C q*δ^(-9*u)*r^q*F.card) ∧
        (∀ W : Submodule ℝ H, Module.finrank ℝ W = M → ∀ r ≥ δ,
          (((F.filter (fun t => ‖t.physicalAxis b δ-renProjection W (t.physicalAxis b δ)‖ ≤ r)).card:ℝ))
            ≤ renGraphPlaneConstant d C q κ*δ^(-9*u)*r^κ*F.card) ∧
        (∀ W : Submodule ℝ H, Module.finrank ℝ W = M → ∀ r ≥ δ, ∀ e ≥ 0, ∀ v : H,
          ((renPlateTubeBand F (fun t => t.physicalPerpAnchor b δ)
            (fun t => t.physicalAxis b δ) e Wᗮ.orthogonalProjection v r).card:ℝ) ≤
              renGraphPlaneConstant d C q κ*δ^(-9*u)*r^κ*F.card) ∧
        (∀ W : Submodule ℝ H, Module.finrank ℝ W = 1 → ∀ r ≥ δ, ∀ e ≥ 0, ∀ v : H,
          ((renPlateTubeBand F (fun t => t.physicalPerpAnchor b δ)
            (fun t => t.physicalAxis b δ) e Wᗮ.orthogonalProjection v r).card:ℝ) ≤
              (2*2^q)*renGraphCapConstant d C q*δ^(-9*u)*r^q*F.card)) := by
  classical
  dsimp only
  let P := renSampleCells b o δ x
  obtain ⟨rep,hrep⟩ := renSampleCells_reps b o δ x
  have hAddr : ∀ p₀ ∈ P, renBushAddress o δ (fun j => b.repr (rep p₀) j)=p₀ :=
    fun p₀ hp₀ => (hrep p₀ hp₀).2
  have hB : ∀ p₀ ∈ P, ∀ j, |b.repr (rep p₀) j| ≤ 1 := by
    intro p₀ hp₀ j
    obtain ⟨i,hi⟩ := (hrep p₀ hp₀).1
    rw [hi,b.repr_apply_apply]
    have hnorm : ‖x i‖ ≤ R := by simpa [mem_closedBall,dist_zero_right] using (hx i).2
    have hh := abs_real_inner_le_norm (b j) (x i)
    rw [b.norm_eq_one,one_mul] at hh
    exact hh.trans (hnorm.trans hR)
  have hRich : ∀ p₀ ∈ P, rep p₀ ∈ renRichRegion
      (renBadSelectedRelation α G m (Cwidth*δ) (ENNReal.ofReal (δ^u))) l (δ^u) := by
    intro p₀ hp₀
    obtain ⟨i,hi⟩ := (hrep p₀ hp₀).1
    rw [hi]
    exact (hx i).1
  have hunit : ∀ i, ‖l i‖ = 1 := fun i => mem_sphere_zero_iff_norm.mp (hl i).2
  obtain ⟨S,E,lists,inc,f,hS,hScard,hList,hCanon,hNear,hRichCount,hMap,hEdge,hBush⟩ :=
    ren_actual_graph_lists hn b o α G m hδ hδ1 hWidth (Real.rpow_nonneg hδ.le _) l
      (fun i => (hl i).1) hunit P rep hAddr hB hRich
  refine ⟨S,E,?_,?_,hScard,hCanon,hEdge,?_⟩
  · exact renSampleCells_card_lower b o hδ hd hs hC.le x (fun i => (hx i).2) hp' hball rep hrep
  · intro v r hr
    exact renSampleCells_relative b o hδ hd hs hC.le x (fun i => (hx i).2) hp' hball rep hrep v r hr
  · intro p₀ hp₀
    let F := RenGraphNetTube.pointBush S E p₀
    have hD : (1:ℝ) ≤ 2*(d:ℝ) := by exact_mod_cast (show 1≤2*d by omega)
    have hL := renGraph_local_counts l (inc p₀) (f p₀) (fun t => t.physicalAxis b δ) M
      hδ hC hD hq hκ hn' (fun i => (hl i).2)
      (fun t ht => mem_sphere_zero_iff_norm.mpr (RenGraphNetTube.physicalAxis_unit b δ t))
      (fun i hi => hNear i (f p₀ i) (hMap p₀ hp₀ i hi).1) (hRichCount p₀ hp₀) hcap hplane
    dsimp only at hL
    have hLow : (n:ℝ)*δ^(5*u)/(renGraphRichConstant d C q) ≤ F.card := by
      simpa only [F,hBush p₀ hp₀,renGraphRichConstant] using hL.1
    have hCap : ∀ v ∈ sphere (0:H) 1, ∀ r ≥ δ,
        (((F.filter (fun t => dist (t.physicalAxis b δ) v ≤ r)).card:ℝ)) ≤
          renGraphCapConstant d C q*δ^(-9*u)*r^q*F.card := by
      simpa only [F,hBush p₀ hp₀,renGraphCapConstant] using hL.2.1
    have hPlane : ∀ W : Submodule ℝ H, Module.finrank ℝ W = M → ∀ r ≥ δ,
        (((F.filter (fun t => ‖t.physicalAxis b δ-renProjection W (t.physicalAxis b δ)‖ ≤ r)).card:ℝ))
          ≤ renGraphPlaneConstant d C q κ*δ^(-9*u)*r^κ*F.card := by
      simpa only [F,hBush p₀ hp₀,renGraphPlaneConstant] using hL.2.2
    refine ⟨hLow,hCap,hPlane,?_,?_⟩
    · intro W hW r hr e he v
      exact renGraph_plate_count_from_plane b δ e r he F v W _ (hPlane W hW r hr)
    · intro W hW r hr e he v
      have hh := renGraph_plate_count_from_caps b (δ:=δ) (e:=e) (r:=r) (q:=q)
        (K:=renGraphCapConstant d C q*δ^(-9*u)*F.card)
        he hδ hr hq F v W hW
        (fun a ha R' hR' => (hCap a ha R' hR').trans_eq (by ring))
      exact hh.trans_eq (by ring)

/-- Physical center bound for the actual occupied grid set. A fixed
original support radius can be reduced at the outset; the mesh contributes
only the additive dδ enlargement. -/
theorem renGraph_sample_center_norm_bound {p : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ H) (o : Fin d → ℝ) {δ R : ℝ}
    (hδ : 0 < δ) (x : Fin p → H) (hx : ∀ i, x i ∈ closedBall (0:H) R)
    (p₀ : Fin d → ℤ) (hp : p₀ ∈ renSampleCells b o δ x) :
    ‖renSampleCellCorner b o δ p₀‖ ≤ R+(d:ℝ)*δ := by
  obtain ⟨rep,hrep⟩ := renSampleCells_reps b o δ x
  obtain ⟨⟨i,hi⟩,hAddr⟩ := hrep p₀ hp
  have hh := renSampleCell_corner_near b o hδ (rep p₀)
  rw [hAddr,hi,dist_comm,dist_eq_norm] at hh
  have hnorm : ‖x i‖ ≤ R := by simpa [mem_closedBall,dist_zero_right] using hx i
  have htri := norm_add_le (renSampleCellCorner b o δ p₀-x i) (x i)
  rw [sub_add_cancel] at htri
  linarith

theorem renGraph_sample_cells_nonempty {p : ℕ} (hp : 0 < p)
    (b : OrthonormalBasis (Fin d) ℝ H) (o : Fin d → ℝ) (δ : ℝ) (x : Fin p → H) :
    (renSampleCells b o δ x).Nonempty :=
  ⟨renSampleCellAddress b o δ (x ⟨0,hp⟩),
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- Positive original sample richness supplies a nonempty finite tube
set, rather than a separate nonemptiness assumption. -/
theorem renGraph_rich_tubes_nonempty {n : ℕ} (hn : 0 < n)
    {δ C q u : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hd : 0 < d)
    (P : Finset (Fin d → ℤ)) (S : Finset (RenGraphNetTube d))
    (E : Finset ((Fin d → ℤ) × RenGraphNetTube d))
    (hP : P.Nonempty)
    (hRich : ∀ p ∈ P,
      (n:ℝ)*δ^(5*u)/(renGraphRichConstant d C q) ≤
        ((RenGraphNetTube.pointBush S E p).card:ℝ)) : S.Nonempty := by
  obtain ⟨p,hp⟩ := hP
  have hpos : 0 < (n:ℝ)*δ^(5*u)/(renGraphRichConstant d C q) := by
    unfold renGraphRichConstant
    positivity
  have hh := hpos.trans_le (hRich p hp)
  have hF : (RenGraphNetTube.pointBush S E p).Nonempty := Finset.card_pos.mp (by exact_mod_cast hh)
  exact hF.mono (Finset.filter_subset _ _)

end
end Falconer
