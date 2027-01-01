import Falconer.ActualRetainedWitnessCount
import Falconer.IntegratedGraph

/-! Retained graph recombination in §4. A positive incidence supplies its own
parallel-test witness, not the witness of the fixed row. The cap partition is
summed before taking the maximum child energy. -/
open MeasureTheory Set
open scoped BigOperators ComplexConjugate
namespace Falconer

theorem retainedAdj_degree_from_incidence
    {A D P Ω X Y E F : Type*}
    [Fintype A] [DecidableEq A] [DecidableEq D] [DecidableEq P]
    [MeasurableSpace Ω] [MeasurableSpace X] [PseudoMetricSpace Y]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {d : ℕ}
    (cols : Finset (A × D)) (u : A × D)
    (μ : Measure Ω) (ν : A → Measure X) (w : Ω → ℝ)
    (b : A → Ω → X → ℂ)
    (active₂ : D → Prop) (φ₁ : A → ℝ) (φ₂ : Y → ℝ)
    (B₁ : Ω → A → E) (ω₀ : Ω) (B₂ : Y → F) (point : D → Y)
    (parent : A → P) (parents : Finset P) (H k : ℕ)
    (grid : D → Fin d → ℤ)
    (s : Finset A) (center : A → E) (cap : Set Ω)
    {τ η W C scale rad : ℝ} (hC : 0 ≤ C) (hscale : 0 ≤ scale)
    (hwidth : τ + τ + η ≤ W) (hsize : scale * (C * (2 * τ)) ≤ (k : ℝ))
    (hparents : ∀ v ∈ cols, parent v.1 ∈ parents)
    (hcap : ∀ a, ∀ᵐ z ∂μ.prod (ν a), 0 < w z.1 → b a z.1 z.2 ≠ 0 → z.1 ∈ cap)
    (hmask : ∀ a ω x, 0 < w ω → b a ω x ≠ 0 →
      (@Finset.filter A (fun l => dist (center l) (center a) ≤ rad ∧
         ‖B₁ ω l - B₁ ω a‖ ≤ W) (Classical.decPred _) s).card ≤ H)
    (hparent : ∀ a l, parent l = parent a → l ∈ s ∧ dist (center l) (center a) ≤ rad)
    (htransfer : ∀ ω ∈ cap, ∀ a l, parent l = parent a →
      ‖(B₁ ω l - B₁ ω a) - (B₁ ω₀ l - B₁ ω₀ a)‖ ≤ η)
    (hInj : Function.Injective grid)
    (hInv : ∀ b b', dist (point b) (point b') ≤ C *
      dist (φ₂ (point b), B₂ (point b)) (φ₂ (point b'), B₂ (point b')))
    (hgrid : ∀ b b' i, ((|grid b i - grid b' i| : ℤ) : ℝ) ≤
      scale * dist (point b) (point b')) :
    let active₁ := fun a => 0 < incidenceMass (μ := μ) (ν := ν a) w (b a)
    letI := Classical.propDecidable
    (cols.filter (RetainedAdj active₁ active₂ φ₁ (φ₂ ∘ point)
      (B₁ ω₀) (B₂ ∘ point) τ u)).card ≤ (parents.card * H) * (2*k+1)^d := by
  classical
  dsimp only
  apply retainedAdj_degree_le cols u _ active₂ φ₁ φ₂ B₁ ω₀ B₂ point
    parent parents H k grid hC hscale hwidth hsize hparents _ hInj hInv hgrid
  intro a ha
  obtain ⟨ω,hω,allowed,hallowed,hmem⟩ :=
    parallelTest_witness_of_mass μ ν w b s a center parent B₁ cap
      (hcap a) (hmask a) (hparent a) ha
  exact ⟨ω,allowed,hallowed,htransfer ω hω a,hmem⟩

/-- A symmetric actual retained relation pays the smaller of the two
orientation degrees. The child energies are bounded only after summing
the cap partition; no cardinality of caps appears on the main term. -/
theorem retainedAdj_integrated_min_degree
    {Z A D E F κ : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (μ : Measure Z) (s : Finset (A × D)) (caps : Finset κ)
    (active₁ : κ → A → Prop) (active₂ : κ → D → Prop)
    (φ₁ : κ → A → ℝ) (φ₂ : κ → D → ℝ)
    (B₁ : κ → A → E) (B₂ : κ → D → F) (τ : ℝ) (N₁ N₂ : ℕ)
    (hdeg₁ : ∀ c ∈ caps, ∀ i ∈ s, letI := Classical.propDecidable
      (s.filter (RetainedAdj (active₁ c) (active₂ c) (φ₁ c) (φ₂ c) (B₁ c) (B₂ c) τ i)).card ≤ N₁)
    (hdeg₂ : ∀ c ∈ caps, ∀ i ∈ s, letI := Classical.propDecidable
      ((s.map (Equiv.prodComm A D).toEmbedding).filter
       (RetainedAdj (active₂ c) (active₁ c) (φ₂ c) (φ₁ c) (B₂ c) (B₁ c) τ i.swap)).card ≤ N₂)
    (U : A × D → Z → ℂ) (w : κ → Z → ℝ)
    (hw : ∀ x c, c ∈ caps → 0 ≤ w c x)
    (hpart : ∀ x, ∑ c ∈ caps, w c x = 1)
    (hchild : ∀ i ∈ s, Integrable (fun x => ‖U i x‖^2) μ)
    (hedge : ∀ c ∈ caps, ∀ i ∈ s, ∀ j ∈ s,
      Integrable (fun x => (w c x : ℂ) * (U i x * conj (U j x))) μ)
    (err : κ → A × D → A × D → ℝ)
    (herr : ∀ c ∈ caps, ∀ i ∈ s, letI := Classical.propDecidable
      ∀ j ∈ s.filter (fun j => ¬RetainedAdj (active₁ c) (active₂ c) (φ₁ c) (φ₂ c) (B₁ c) (B₂ c) τ i j),
       ‖∫ x, (w c x : ℂ) * (U i x * conj (U j x)) ∂μ‖ ≤ err c i j)
    (H : ℝ) (hH : ∀ i ∈ s, (∫ x, ‖U i x‖^2 ∂μ) ≤ H) :
    letI := Classical.propDecidable
    (∫ x, ‖∑ i ∈ s, U i x‖^2 ∂μ) ≤
      (min N₁ N₂ : ℕ) * (s.card : ℝ) * H +
      ∑ c ∈ caps, ∑ i ∈ s, ∑ j ∈ s.filter
        (fun j => ¬RetainedAdj (active₁ c) (active₂ c) (φ₁ c) (φ₂ c) (B₁ c) (B₂ c) τ i j), err c i j := by
  classical
  let Adj := fun c => RetainedAdj (active₁ c) (active₂ c) (φ₁ c) (φ₂ c) (B₁ c) (B₂ c) τ
  have hdeg : ∀ c ∈ caps, ∀ i ∈ s, (s.filter (Adj c i)).card ≤ min N₁ N₂ := by
    intro c hc i hi
    exact retainedAdj_card_le_min s (active₁ c) (active₂ c) (φ₁ c) (φ₂ c) (B₁ c) (B₂ c) τ i
      (hdeg₁ c hc i hi) (hdeg₂ c hc i hi)
  have herr' : ∀ c ∈ caps, ∀ i ∈ s, ∀ j ∈ s.filter (fun j => ¬Adj c i j),
      ‖∫ x, (w c x : ℂ)*(U i x*conj (U j x)) ∂μ‖ ≤ err c i j := by
    intro c hc i hi j hj
    apply herr c hc i hi j
    exact (@Finset.mem_filter _ (fun j => ¬RetainedAdj (active₁ c) (active₂ c) (φ₁ c) (φ₂ c) (B₁ c) (B₂ c) τ i j)
      (Classical.decPred _) s j).mpr (Finset.mem_filter.mp hj)
  refine (integrated_graph_energy_le μ s caps Adj
    (fun c => retainedAdj_symm _ _ _ _ _ _ _) _ hdeg U w hw hpart hchild hedge err herr').trans ?_
  have hsum : (∑ c ∈ caps, ∑ i ∈ s, ∑ j ∈ s.filter (fun j => ¬Adj c i j),err c i j) =
      ∑ c ∈ caps, ∑ i ∈ s, ∑ j ∈ s.filter (fun j =>
        ¬RetainedAdj (active₁ c) (active₂ c) (φ₁ c) (φ₂ c) (B₁ c) (B₂ c) τ i j),err c i j := by
    apply Finset.sum_congr rfl
    intro c hc
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr _ (fun _ _ => rfl)
    apply Finset.ext
    intro j
    simp only [Finset.mem_filter,Adj]
  rw [hsum]
  have hmain : (min N₁ N₂ : ℕ) * (∑ i ∈ s, ∫ x, ‖U i x‖^2 ∂μ) ≤
      (min N₁ N₂ : ℕ) * (s.card:ℝ)*H := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    calc
      _ ≤ ∑ _i ∈ s, H := Finset.sum_le_sum hH
      _ = _ := by simp [nsmul_eq_mul]
  refine (add_le_add_right hmain _).trans ?_
  apply le_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr _ (fun _ _ => rfl)
  apply Finset.ext
  intro j
  simp only [Finset.mem_filter]


/-- Four model splitting factors, one row count, and the radial
change of depth yield exactly the two profile increments S=d/2. -/
theorem retained_graph_normalization {R : ℝ} (hR : 0 < R)
    (I₁ I₂ dstep A₁ A₂ k loss : ℝ)
    (h₁ : A₁ = I₁ - dstep/2) (h₂ : A₂ = I₂ - dstep/2) :
    (R^(-I₁) * R^(-I₂))^2 * R^(I₁+I₂) * R^dstep * R^(k+loss) =
      R^(-(A₁+A₂)+k+loss) := by
  rw [← Real.rpow_add hR, ← Real.rpow_mul_natCast hR.le,
      ← Real.rpow_add hR, ← Real.rpow_add hR, ← Real.rpow_add hR]
  congr 1
  push_cast
  linarith


/-- A normalized retained graph coefficient, including the losses in each
count. The radial factor is the ratio between parent and child shell
normalizations. The remainder is already normalized and is paid once. -/
theorem retained_graph_normalized_bound
    {R I₁ I₂ dstep A₁ A₂ k₁ k₂ lossC lossD H err count degree energy : ℝ}
    (hR : 0 < R) (hH : 0 ≤ H) (hcount : 0 ≤ count) (hdegree : 0 ≤ degree)
    (hC : count ≤ R^(I₁+I₂+lossC))
    (hD : degree ≤ R^(min k₁ k₂+lossD))
    (h₁ : A₁ = I₁-dstep/2) (h₂ : A₂ = I₂-dstep/2)
    (henergy : energy ≤
      (R^(-I₁)*R^(-I₂))^2 * R^dstep * degree * count * H + err) :
    energy ≤ R^(-(A₁+A₂)+min k₁ k₂+lossC+lossD)*H+err := by
  refine henergy.trans (add_le_add_right ?_ _)
  calc
    _ ≤ (R^(-I₁)*R^(-I₂))^2 * R^dstep *
        R^(min k₁ k₂+lossD) * R^(I₁+I₂+lossC) * H := by
      gcongr
    _ = _ := by
      rw [← Real.rpow_add hR, ← Real.rpow_mul_natCast hR.le,
        ← Real.rpow_add hR, ← Real.rpow_add hR, ← Real.rpow_add hR]
      congr 2
      push_cast
      linarith


/-- The actual radial ratio of the parent and child energy scales,
when R=2^N, dstep=d(p-a)/N. The exponent is signed; no truncated
natural subtraction is required. -/
theorem retained_graph_radial_ratio (N : ℕ) (hN : 0 < N) (d : ℕ)
    (a p v : ℝ) :
    (2:ℝ)^(d*(v-a)) = ((2:ℝ)^N)^((d:ℝ)*(p-a)/N) *
      (2:ℝ)^(d*(v-p)) := by
  rw [← Real.rpow_natCast (2:ℝ) N, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 1
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp [hN']
  <;> ring

/-- Parent transform splitting and the weighted graph integral give the
actual model-normalized parent energy. The explicit (R^{dstep}) ratio is
the previous radial identity. Errors are kept in their original edge sum. -/
theorem retained_graph_parent_energy
    {Z L : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (s : Finset L) (U : L → Z → ℂ) (F : Z → ℂ)
    {R I₁ I₂ dstep A₁ A₂ k₁ k₂ lossC lossD H childScale errRaw : ℝ}
    (hR : 0 < R) (hH : 0 ≤ H) (hcs : 0 < childScale)
    (degree : ℕ) (hcount : (s.card : ℝ) ≤ R^(I₁+I₂+lossC))
    (hdegree : (degree:ℝ) ≤ R^(min k₁ k₂+lossD))
    (h₁ : A₁ = I₁-dstep/2) (h₂ : A₂ = I₂-dstep/2)
    (hsplit : ∀ x, F x = ((R^(-I₁)*R^(-I₂) : ℝ) : ℂ) * ∑ i ∈ s, U i x)
    (hgraph : (∫ x, ‖∑ i ∈ s, U i x‖^2 ∂μ) ≤
      (degree:ℝ)*(s.card:ℝ)*(H/childScale) + errRaw) :
    (R^dstep*childScale) * (∫ x, ‖F x‖^2 ∂μ) ≤
      R^(-(A₁+A₂)+min k₁ k₂+lossC+lossD)*H +
      ((R^(-I₁)*R^(-I₂))^2*R^dstep*childScale)*errRaw := by
  let c := R^(-I₁)*R^(-I₂)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hsq : (fun x => ‖F x‖^2) = fun x => c^2*‖∑ i ∈ s,U i x‖^2 := by
    funext x
    rw [hsplit,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    change (|c| * _)^2 = _
    rw [abs_of_nonneg hc,mul_pow]
  rw [hsq,integral_const_mul]
  apply retained_graph_normalized_bound hR hH (Nat.cast_nonneg _) (Nat.cast_nonneg _)
     hcount hdegree h₁ h₂
  rw [← mul_assoc]
  calc
    _ ≤ (R^dstep*childScale*c^2) * ((degree:ℝ)*(s.card:ℝ)*(H/childScale)+errRaw) :=
      mul_le_mul_of_nonneg_left hgraph (by positivity)
    _ = _ := by
      dsimp [c]
      field_simp [hcs.ne']
      <;> ring


/-- End-to-end normalized graph inequality after the whole-label rejection
integrals are estimated. This applies to the actual retained relation (C)
via the preceding degree and symmetry lemmas. It uses the maximum of
normalized child energies and the actual integrated cap partition. -/
theorem retained_graph_energy_model
    {Z L κ : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (s : Finset L) (caps : Finset κ)
    (Adj : κ → L → L → Prop) [∀ c, DecidableRel (Adj c)]
    (hsym : ∀ c, Symmetric (Adj c)) (degree : ℕ)
    (hdeg : ∀ c ∈ caps, ∀ i ∈ s, (s.filter (Adj c i)).card ≤ degree)
    (U : L → Z → ℂ) (w : κ → Z → ℝ) (F : Z → ℂ)
    (hw : ∀ x c, c ∈ caps → 0 ≤ w c x)
    (hpart : ∀ x, ∑ c ∈ caps, w c x = 1)
    (hchild : ∀ i ∈ s, Integrable (fun x => ‖U i x‖^2) μ)
    (hedge : ∀ c ∈ caps, ∀ i ∈ s, ∀ j ∈ s,
      Integrable (fun x => (w c x : ℂ)*(U i x*conj (U j x))) μ)
    (err : κ → L → L → ℝ)
    (herr : ∀ c ∈ caps, ∀ i ∈ s, ∀ j ∈ s.filter (fun j => ¬Adj c i j),
      ‖∫ x, (w c x : ℂ)*(U i x*conj (U j x)) ∂μ‖ ≤ err c i j)
    {R I₁ I₂ dstep A₁ A₂ k₁ k₂ lossC lossD H childScale : ℝ}
    (hR : 0 < R) (hH : 0 ≤ H) (hcs : 0 < childScale)
    (hcount : (s.card:ℝ) ≤ R^(I₁+I₂+lossC))
    (hdegree : (degree:ℝ) ≤ R^(min k₁ k₂+lossD))
    (h₁ : A₁ = I₁-dstep/2) (h₂ : A₂ = I₂-dstep/2)
    (hsplit : ∀ x, F x = ((R^(-I₁)*R^(-I₂) : ℝ) : ℂ) * ∑ i ∈ s, U i x)
    (hMax : ∀ i ∈ s, childScale*(∫ x, ‖U i x‖^2 ∂μ) ≤ H) :
    (R^dstep*childScale)*(∫ x, ‖F x‖^2 ∂μ) ≤
      R^(-(A₁+A₂)+min k₁ k₂+lossC+lossD)*H +
        ((R^(-I₁)*R^(-I₂))^2*R^dstep*childScale)*
          ∑ c ∈ caps, ∑ i ∈ s, ∑ j ∈ s.filter (fun j => ¬Adj c i j), err c i j := by
  apply retained_graph_parent_energy μ s U F hR hH hcs degree hcount hdegree h₁ h₂ hsplit
  refine (integrated_graph_energy_le μ s caps Adj hsym degree hdeg U w hw hpart hchild hedge err herr).trans ?_
  apply add_le_add_right
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ _i ∈ s, H/childScale := Finset.sum_le_sum (fun i hi =>
      (le_div_iff₀ hcs).mpr (by simpa [mul_comm] using hMax i hi))
    _ = _ := by simp [nsmul_eq_mul]


/-- Actual model-normalized endpoint transform split on measurable
disjoint occupied children. All oscillatory symbols stay inside the
original measure integrals. -/
theorem model_normalized_child_transform_split
    {X L : Type*} [MeasurableSpace X] (μ : Measure X) (s : Finset L)
    (cell : L → Set X) (parent : Set X) (f : X → ℂ)
    (hcover : parent = ⋃ i ∈ s, cell i)
    (hmeas : ∀ i ∈ s, MeasurableSet (cell i))
    (hdisj : Set.PairwiseDisjoint (↑s) cell)
    (hint : ∀ i ∈ s, IntegrableOn f (cell i) μ)
    {M₁ M₂ : ℝ} (hM₂ : 0 < M₂) :
    (∫ x in parent, f x ∂μ)/(M₁:ℂ) =
      ((M₂/M₁:ℝ):ℂ) * ∑ i ∈ s, (∫ x in cell i, f x ∂μ)/(M₂:ℂ) := by
  rw [integral_transform_eq_sum_disjoint_cells μ s cell parent f hcover hmeas hdisj hint,
    Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Complex.ofReal_div]
  have hn : (M₂:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM₂.ne'
  by_cases h₁ : (M₁:ℂ) = 0
  · simp [h₁]
  · field_simp [hn,h₁] <;> ring

/-- Exact combined row profile of the two independently angled transforms.
The product of model ratios is the single scalar in the parent transform;
squaring it creates all four splitting factors. -/
theorem model_normalized_pair_transform_split
    {A D : Type*} (s : Finset A) (t : Finset D)
    (u : A → ℂ) (v : D → ℂ) (c₁ c₂ : ℝ) :
    ((c₁:ℂ)*∑ i ∈ s, u i)*((c₂:ℂ)*∑ j ∈ t, v j) =
      ((c₁*c₂:ℝ):ℂ)*∑ z ∈ s ×ˢ t, u z.1*v z.2 := by
  rw [Finset.sum_product,Complex.ofReal_mul]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  ring

end Falconer
