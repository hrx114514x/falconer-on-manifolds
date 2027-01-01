import Falconer.ActualLiteralNamedFullWitness
open Set
namespace Falconer

/-- The actual width-level index is part of the same descent frame. -/
def ActualDescentFrame.level : ActualDescentFrame→ℕ
  | .positive _ _ i=>i
  | .angular _ _ _ _ i=>i

/-- The persistent original base interval is owned by each angular
episode, and its high-frequency gap remains within the one fixed
slack. The level budget is paid by the actual decreasing frame rank;
thus one global J=2N+1 works for every original child. -/
def ActualDescentFrame.historyGood (N s:ℕ) (x:ActualDescentFrame) : Prop :=
  x.start≤x.finish ∧ x.finish≤N ∧ x.level+x.rank N≤2*N ∧
  match x with
  | .positive ..=>True
  | .angular a₀ t₀ a v _=>a₀≤a ∧ v≤t₀ ∧ t₀-v≤s ∧ t₀≤N

theorem ActualDescentFrame.historyGood_level {N s:ℕ} {x:ActualDescentFrame}
    (hx:x.historyGood N s) : x.level≤2*N :=
  (Nat.le_add_right _ _).trans hx.2.2.1

theorem ActualDescentFrame.historyGood_outer {N c s:ℕ} (hc:c≤N) :
    (ActualDescentFrame.angular c N c N 0).historyGood N s := by
  simp [ActualDescentFrame.historyGood,ActualDescentFrame.start,ActualDescentFrame.finish,
    ActualDescentFrame.rank,ActualDescentFrame.level]
  omega

theorem ActualNamedStep.level_rank {A:ℕ→ℝ} {q s N:ℕ} (hq:0<q) (hs:0<s)
    {x y:ActualDescentFrame} {k:FalconerStep} (h:ActualNamedStep A q s N x y k) :
    y.level+y.rank N≤x.level+x.rank N := by
  have hd := h.depths hq hs
  cases h <;> simp only [ActualDescentFrame.level,ActualDescentFrame.rank,ActualDescentFrame.start,
    ActualDescentFrame.finish] at * <;> omega

theorem ActualNamedStep.historyGood {A:ℕ→ℝ} {q s N:ℕ} (hq:0<q) (hs:0<s)
    {x y:ActualDescentFrame} {k:FalconerStep}
    (h:ActualNamedStep A q s N x y k) (hx:x.historyGood N s) :
    y.historyGood N s := by
  obtain ⟨_,_,hy,hyn,hrank⟩ := h.depths hq hs
  have hlevel := (h.level_rank hq hs).trans hx.2.2.1
  refine ⟨hy,hyn,hlevel,?_⟩
  cases h <;> simp only [ActualDescentFrame.historyGood,ActualDescentFrame.start,
    ActualDescentFrame.finish,ActualDescentFrame.level,ActualDescentFrame.rank] at * <;> omega
end Falconer
