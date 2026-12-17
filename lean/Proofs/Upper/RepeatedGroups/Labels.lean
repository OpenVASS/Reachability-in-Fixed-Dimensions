import Statements.RepeatedGroups
import Proofs.Upper.PackedSupport.Theorem
import Proofs.Upper.VisitReadings.Support

/-! Complete groups repeat every letter and threshold.
Transfer a threshold reached at any boundary to an entrance
in the final group, including the case of a shared endpoint. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Greedy.Marks

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {Ω : Finset (Letter d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
    {u v w t : List (View d P)} {Y Y' : View d P}
    {gs hs : List (List (View d P))} {tag : View d P → Finset (Kind d P)}

noncomputable def gapLetters (Λ : Finset (GapLabel d P)) : Finset (Letter d P) := by
  classical
  exact Λ.biUnion Prod.fst

theorem gap_uses (hu : Uses (gapLabel B τ) Λ gs) :
    Uses Visit.letter (gapLetters Λ) (trail gs.flatten) := by
  classical
  intro F hF
  obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp hF
  obtain ⟨g,hg,hY⟩ := List.mem_flatten.mp hY
  exact Finset.mem_biUnion.mpr ⟨_,hu _ hg,
    List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_map_of_mem hY))⟩

theorem gap_full (hf : Greedy.Full (gapLabel B τ) Λ gs) :
    Greedy.Full Visit.letter (gapLetters Λ) (trail gs.flatten) := by
  classical
  intro I hi
  obtain ⟨q,hq,hi⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨g,hg,rfl⟩ := hf _ hq
  have hh : I ∈ ((trail g).map Visit.letter).toFinset := hi
  obtain ⟨F,hF,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hh)
  obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp hF
  exact ⟨_,List.mem_map_of_mem (List.mem_flatten.mpr ⟨_,hg,hY⟩),rfl⟩

theorem gap_complete (hb : Greedy.Blocks (gapLabel B τ) Λ k gs) :
    Complete Visit.letter (gapLetters Λ) k (trail gs.flatten) := by
  induction hb with
  | nil => exact .nil
  | cons h _ _ ih =>
    simp only [List.flatten_append,trail,List.map_append]
    exact .cons (gap_full h) ih

theorem gap_seen (hu : Uses (gapLabel B τ) Λ gs)
    (hf : Greedy.Full (gapLabel B τ) Λ hs) (hy : Y ∈ gs.flatten)
    (hj : j ≤ d+1) (hl : B.small τ.2.1 j ≤ Y.entry i₀) :
    ∃ Y' ∈ hs.flatten, B.small τ.2.1 j ≤ Y'.entry i₀ := by
  classical
  obtain ⟨g,hg,hy⟩ := List.mem_flatten.mp hy
  obtain ⟨g',hg',hh⟩ := hf _ (hu _ hg)
  have hh' : (i₀,⟨j,by omega⟩) ∈ (gapLabel B τ g').2 := by
    rw [hh]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Y,hy,hl⟩
  obtain ⟨Y',hY',hl'⟩ := (Finset.mem_filter.mp hh').2
  exact ⟨_,List.mem_flatten.mpr ⟨_,hg',hY'⟩,hl'⟩

theorem gap_repeated (hu : Uses (gapLabel B τ) Λ gs)
    (hf : Greedy.Full (gapLabel B τ) Λ hs)
    (he : gs.flatten = u ++ hs.flatten)
    (hr : Recorded x gs.flatten) :
    Repeated B τ.2.1 τ.1 x (trail u) (trail hs.flatten) := by
  have hr' : Recorded x (u++hs.flatten) := he ▸ hr
  rintro i _ j hj ⟨ts,ht,hl⟩
  obtain ⟨ys,⟨zs,hzs⟩,rfl⟩ := List.prefix_map_iff.mp ht
  subst u
  cases zs with
  | nil =>
    simp only [List.append_nil] at *
    exact ⟨[],List.nil_prefix,by simpa using hl⟩
  | cons Y zs =>
    have hY : Y ∈ gs.flatten := by rw [he];simp
    have hentry := hr'.split.1 ys Y zs rfl
    obtain ⟨Y',hY',hl'⟩ := gap_seen hu hf hY hj (i₀ := i) (by rw [hentry];exact hl)
    obtain ⟨us,vs,huv⟩ := List.append_of_mem hY'
    rw [hr'.split.2 us Y' vs huv] at hl'
    exact ⟨_,List.prefix_map_iff.mpr ⟨_,⟨_,huv.symm⟩,rfl⟩,hl'⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
