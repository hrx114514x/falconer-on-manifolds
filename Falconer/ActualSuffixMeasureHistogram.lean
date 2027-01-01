import Falconer.PositiveSuffixHistogram
import Falconer.TranslatedBinCollision
import Falconer.ActualSuffixPhysicalCellCollision

open Set MeasureTheory Metric
open scoped ENNReal BigOperators
namespace Falconer
noncomputable section
open TranslatedBinCollision

def suffixMeasureHist (μ : Measure ℝ) (ε : ℝ) (j : ℤ) : ℝ :=
  (mass μ ε j).toReal

theorem suffixMeasureHist_nonneg (μ : Measure ℝ) (ε : ℝ) (j : ℤ) :
    0≤suffixMeasureHist μ ε j := ENNReal.toReal_nonneg

/-- The actual fine-bin self-energy of any finite distance law is
summable and bounded by the original collision mass. -/
theorem suffixMeasureHist_energy (μ : Measure ℝ) [IsFiniteMeasure μ] {ε : ℝ} (hε : 0<ε) :
    Summable (fun j : ℤ => (suffixMeasureHist μ ε j)^2) ∧
    ∑' j : ℤ, (suffixMeasureHist μ ε j)^2 ≤ ((μ.prod μ) (collision ε 1 0)).toReal := by
  have h := self_bin_mass_le hε μ
  have hfinite : (∑' j : ℤ, mass μ ε j * mass μ ε j)≠⊤ :=
    ne_top_of_le_ne_top (measure_ne_top _ _) h
  have hs := ENNReal.summable_toReal hfinite
  have he (j : ℤ) : (mass μ ε j * mass μ ε j).toReal = (suffixMeasureHist μ ε j)^2 := by
    rw [ENNReal.toReal_mul,pow_two]
    rfl
  refine ⟨hs.congr he,?_⟩
  have HH := ENNReal.tsum_toReal_eq
    (f := fun j : ℤ => mass μ ε j * mass μ ε j)
    (fun j => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
  simp_rw [he] at HH
  rw [← HH]
  exact ENNReal.toReal_mono (measure_ne_top _ _) h

/-- Collision at any fixed enlarged width costs the exact original
fine-bin squared mass sum, not a stronger collision input. -/
theorem suffixMeasureHist_collision_le (μ : Measure ℝ) [IsFiniteMeasure μ]
    {ε C : ℝ} (hε : 0<ε) (hC : 0≤C) :
    ((μ.prod μ) (collision ε C 0)).toReal ≤
      (((2*⌈C⌉+3).toNat:ℕ):ℝ)*(∑' j, (suffixMeasureHist μ ε j)^2) := by
  have hs := self_bin_mass_le hε μ
  have hfin : (∑' j : ℤ,mass μ ε j*mass μ ε j)≠⊤ :=
    ne_top_of_le_ne_top (measure_ne_top _ _) hs
  have hcross : (μ.prod μ) (collision ε C 0) ≤
      ((2*⌈C⌉+3).toNat:ℝ≥0∞)*(∑' j : ℤ,mass μ ε j*mass μ ε j) := by
    calc
      _ ≤ (μ.prod μ) (⋃ j ∈ offsets C, ⋃ k : ℤ,binPair ε k (binIndex ε 0+j)) :=
        measure_mono (collision_subset_union hε hC)
      _ ≤ ∑ j∈offsets C, (μ.prod μ) (⋃ k : ℤ,binPair ε k (binIndex ε 0+j)) :=
        measure_biUnion_finset_le _ _
      _ ≤ ∑ _j∈offsets C, ∑' j : ℤ,mass μ ε j*mass μ ε j := by
        apply Finset.sum_le_sum
        intro j hj
        rw [offset_pair_mass hε]
        refine (offset_cauchy_schwarz _ _ _).trans_eq ?_
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        norm_num
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,offsets_card C hC]
  have HH := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hfin) hcross
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast] at HH
  have H' := ENNReal.tsum_toReal_eq
    (f := fun j : ℤ => mass μ ε j * mass μ ε j)
    (fun j => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
  rw [H'] at HH
  simpa [suffixMeasureHist,pow_two,ENNReal.toReal_mul] using HH

/-- Original finite measure sums have exactly the histograms obtained
by summing the original product histograms, including every bin. -/
theorem suffixMeasureHist_finset_sum {I : Type*} (s : Finset I)
    (μ : I→Measure ℝ) (hfin : ∀ i∈s, IsFiniteMeasure (μ i)) {ε : ℝ} (hε : 0<ε) (j : ℤ) :
    suffixMeasureHist (∑ i∈s, μ i) ε j = ∑ i∈s, suffixMeasureHist (μ i) ε j := by
  unfold suffixMeasureHist mass
  rw [Measure.finset_sum_apply]
  exact ENNReal.toReal_sum (fun i hi => by
    letI := hfin i hi
    exact measure_ne_top _ _)


/-- Each coarse group's mass-square is present in the coarse
collision of the total ORIGINAL positive distance measure, using
the genuine supports of the summands. No disjointness in the image
distance variable is required. -/
theorem suffix_coarse_group_mass_sq {G : Type*} [Fintype G]
    (μ : G → Measure ℝ) [∀g, IsFiniteMeasure (μ g)]
    (s : G → Set ℝ) (hs : ∀ g, MeasurableSet (s g))
    (hfull : ∀g, μ g (s g)=μ g univ)
    {ε C : ℝ} (hdiam : ∀g, ∀ x∈s g, ∀ y∈s g, |x-y|≤C*ε) :
    ∑ g : G, ((μ g univ).toReal)^2 ≤
      (((Measure.sum μ).prod (Measure.sum μ)) (collision ε C 0)).toReal := by
  classical
  have hself (g : G) : (μ g univ)^2 ≤ ((μ g).prod (μ g)) (collision ε C 0) := by
    have hsub : s g ×ˢ s g ⊆ collision ε C 0 := by
      intro p hp
      simpa [collision] using hdiam g p.1 hp.1 p.2 hp.2
    have H := measure_mono (μ:=(μ g).prod (μ g)) hsub
    rw [Measure.prod_prod,hfull g] at H
    simpa [pow_two] using H
  have H : ∑ g : G, (μ g univ)^2 ≤ ((Measure.sum μ).prod (Measure.sum μ)) (collision ε C 0) := by
    rw [Measure.prod_sum,Measure.sum_apply _ (measurableSet_collision ..),tsum_fintype,Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro g hg
    exact (hself g).trans (Finset.single_le_sum (f := fun g' => ((μ g).prod (μ g')) (collision ε C 0))
      (fun _ _ => zero_le _) (Finset.mem_univ g))
  have hfin : ∀ g : G, (μ g univ)^2≠⊤ := fun g => ENNReal.pow_ne_top (measure_ne_top _ _)
  have hh := ENNReal.toReal_mono (measure_ne_top _ _) H
  rw [ENNReal.toReal_sum (fun g _ => hfin g)] at hh
  simpa [ENNReal.toReal_pow] using hh

/-- The actual enlarged coarse-center interval gives the bounded
number of groups touching any one fine line-bin. The finite image
laws are not assumed to be discrete or to have densities. -/
theorem suffix_measure_group_overlap {G : Type*} [Fintype G]
    (ι : G ↪ ℤ) (μ : G → Measure ℝ) [∀g, IsFiniteMeasure (μ g)]
    {ef ec : ℝ} (hef : 0<ef) (hec : 0<ec) (hfe : ef≤ec)
    (r : ℕ) (hr : 1≤r)
    (hfull : ∀g, ∀ᵐ x ∂μ g, |x/ec-(ι g:ℝ)| ≤ (r:ℝ)-1) (j : ℤ) :
    (Finset.univ.filter (fun g => suffixMeasureHist (μ g) ef j≠0)).card≤2*r+1 := by
  classical
  let S : Finset G := Finset.univ.filter (fun g => suffixMeasureHist (μ g) ef j≠0)
  have H (g : G) (hg : g∈S) : |(ι g:ℝ)-(j:ℝ)*ef/ec|≤r := by
    let T := {x : ℝ | |x/ec-(ι g:ℝ)|≤(r:ℝ)-1}
    have hb : (μ g) (bin ef j)≠0 := by
      intro he
      exact (Finset.mem_filter.mp hg).2 (by simp [suffixMeasureHist,mass,he])
    have hae : (bin ef j ∩ T : Set ℝ) =ᵐ[μ g] bin ef j := by
      filter_upwards [hfull g] with x hx
      apply propext
      change (x∈bin ef j ∧ x∈T) ↔ x∈bin ef j
      have ht : x∈T := hx
      exact and_iff_left ht
    have hne : (bin ef j ∩ T).Nonempty := by
      by_cases Hn : (bin ef j ∩ T).Nonempty
      · exact Hn
      · exfalso
        have hz := measure_congr hae
        rw [Set.not_nonempty_iff_eq_empty.mp Hn,measure_empty] at hz
        exact hb hz.symm
    obtain ⟨x,hx,hxt⟩ := hne
    have hxj := (mem_bin_iff hef).mp hx
    have hxbound : |x/ec-(j:ℝ)*ef/ec|≤1 := by
      rw [← sub_div,abs_div,abs_of_pos hec]
      apply (div_le_iff₀ hec).2
      rw [abs_of_nonneg (sub_nonneg.mpr hxj.1)]
      linarith [hxj.2,hfe]
    calc
      _ = |((ι g:ℝ)-x/ec)+(x/ec-(j:ℝ)*ef/ec)| := by ring_nf
      _ ≤ |(ι g:ℝ)-x/ec|+|x/ec-(j:ℝ)*ef/ec| := abs_add_le _ _
      _ ≤ ((r:ℝ)-1)+1 := add_le_add (by rwa [abs_sub_comm]) hxbound
      _ = _ := by ring
  let T := S.map ι
  -- every coarse integer index is itself its floor; use measured support.
  have hT : ∀ g∈T, |(g:ℝ)-(j:ℝ)*ef/ec|≤r := by
    intro g hg
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hg
    exact H i hi
  have hcount := suffix_scaled_center_overlap T (fun _ => (1:ℝ))
    ((j:ℝ)*ef/ec) (fun g => (g:ℝ)) r (fun _ _ => Int.floor_intCast _)
    (fun g hg _ => hT g hg)
  simpa [S,T] using hcount


/-- The measured suffix grouping bound: the actual fine-bin squared
mass input per original product is paid by its projection estimate.
Overlap of actual coarse-center intervals is bounded independently
of the number of products. The coarse collision of the total positive
law contains every group mass-square. This is an exact measure-level
comparison, not a finite atomic surrogate. -/
theorem suffix_grouped_measure_collision
    {G I : Type*} [Fintype G] [DecidableEq G] (ι : G ↪ ℤ)
    (members : G → Finset I) (μ : I → Measure ℝ) [∀ i,IsFiniteMeasure (μ i)]
    {ef ec Cf K : ℝ} (hef : 0<ef) (hec : 0<ec) (hfe : ef≤ec)
    (hCf : 0≤Cf) (hK : 0≤K)
    (r : ℕ) (hr : 1≤r)
    (hlocal : ∀ g, ∀ i∈members g,
      (((μ i).prod (μ i)) (collision ef 1 0)).toReal ≤ K*((μ i univ).toReal)^2)
    (hfull : ∀g, ∀ᵐ x ∂(∑ i∈members g, μ i), |x/ec-(ι g:ℝ)|≤(r:ℝ)-1) :
    let law := Measure.sum (fun g : G => ∑ i∈members g, μ i)
    ((law.prod law) (collision ef Cf 0)).toReal ≤
      (((2*⌈Cf⌉+3).toNat:ℕ):ℝ)*((2*r+1:ℕ):ℝ)*K*
        ((law.prod law) (collision ec (2*r) 0)).toReal := by
  classical
  let ν : G → Measure ℝ := fun g => ∑ i∈members g, μ i
  let law := Measure.sum ν
  haveI : ∀ g, IsFiniteMeasure (ν g) := by intro g; dsimp [ν]; infer_instance
  haveI : IsFiniteMeasure law := by dsimp [law]; infer_instance
  have hgroupHist (g : G) (j : ℤ) : suffixMeasureHist (ν g) ef j =
      ∑ i∈members g, suffixMeasureHist (μ i) ef j :=
    suffixMeasureHist_finset_sum (members g) μ (fun i _ => inferInstance) hef j
  have htotalHist (j : ℤ) : suffixMeasureHist law ef j =
      ∑ g : G, ∑ i∈members g,suffixMeasureHist (μ i) ef j := by
    rw [show law=∑ g,ν g from Measure.sum_fintype _,
      suffixMeasureHist_finset_sum Finset.univ ν (fun g _ => inferInstance) hef]
    exact Finset.sum_congr rfl (fun g _ => hgroupHist g j)
  have Hover (j : ℤ) : (Finset.univ.filter (fun g : G =>
      (∑ i∈members g,suffixMeasureHist (μ i) ef j)≠0)).card≤2*r+1 := by
    simp_rw [← hgroupHist]
    exact suffix_measure_group_overlap ι ν hef hec hfe r hr hfull j
  have Hhist := suffix_hist_grouped_tsum (groups := Finset.univ) members
    (fun i j => suffixMeasureHist (μ i) ef j) (fun i => (μ i univ).toReal) hK
    (fun g hg i hi => ENNReal.toReal_nonneg)
    (fun g hg i hi => (suffixMeasureHist_energy (μ i) hef).1)
    (fun g hg i hi => (suffixMeasureHist_energy (μ i) hef).2.trans (hlocal g i hi))
    (2*r+1) Hover
  have hhist : (∑' j : ℤ,(suffixMeasureHist law ef j)^2)≤
      ((2*r+1:ℕ):ℝ)*K*∑ g : G,((ν g univ).toReal)^2 := by
    simp_rw [htotalHist]
    refine Hhist.2.trans_eq ?_
    congr 1
    apply Finset.sum_congr rfl
    intro g hg
    congr 1
    dsimp [ν]
    rw [Measure.finset_sum_apply]
    exact (ENNReal.toReal_sum (fun i hi => measure_ne_top _ _)).symm
  let T (g : G) := {x : ℝ | |x/ec-(ι g:ℝ)|≤(r:ℝ)-1}
  have hT : ∀ g, MeasurableSet (T g) := by
    intro g
    unfold T
    exact measurableSet_le (by fun_prop : Measurable (fun x : ℝ => |x/ec-(ι g:ℝ)|)) measurable_const
  have hmass : ∀g, ν g (T g)=ν g univ := by
    intro g
    apply measure_congr
    filter_upwards [hfull g] with x hx
    apply propext
    change (|x/ec-(ι g:ℝ)|≤(r:ℝ)-1) ↔ True
    simp [hx]
  have hdiam : ∀g, ∀ x∈T g, ∀ y∈T g, |x-y|≤(2*(r:ℝ))*ec := by
    intro g x hx y hy
    have hx' : |x/ec-(ι g:ℝ)|≤(r:ℝ)-1 := hx
    have hy' : |y/ec-(ι g:ℝ)|≤(r:ℝ)-1 := hy
    have H : |x/ec-y/ec|≤2*(r:ℝ) := by
      calc
        _ = |(x/ec-(ι g:ℝ))-(y/ec-(ι g:ℝ))| := by ring_nf
        _ ≤ |x/ec-(ι g:ℝ)|+|y/ec-(ι g:ℝ)| := abs_sub _ _
        _ ≤ _ := by linarith
    rw [← sub_div,abs_div,abs_of_pos hec] at H
    exact (div_le_iff₀ hec).mp H
  have hcoarse := suffix_coarse_group_mass_sq ν T hT hmass hdiam
  have hFine := suffixMeasureHist_collision_le law hef hCf
  refine hFine.trans (mul_le_mul_of_nonneg_left hhist (by positivity)) |>.trans ?_
  rw [mul_assoc,← mul_assoc (((2*⌈Cf⌉+3).toNat:ℕ):ℝ),
      ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hcoarse (by positivity)

end
end Falconer
