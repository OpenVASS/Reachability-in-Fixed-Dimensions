import Proofs.Upper.MiddleList.Span

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Linear.Grouping

variable {d L B M U X : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {F Z W : Journey d} {H K : Space d} {J : Finset (Fin d)} {i : Fin d}
  {s t : Chain d}


variable {l r P D : ℕ} {A : Middle d} {T : Track d l} {C : Spine d l r}
  {js : List (Journey d)} {bs : List (Arc d)}

namespace Track

def one (F : Journey d) : Track d 1 :=
  ⟨fun _ => F,Fin.cons F.start (fun _ => F.finish),fun _ => []⟩

def push (F : Journey d) (a : Arc d) (T : Track d l) : Track d (l+1) :=
  ⟨Fin.cons F T.visit,Fin.cons F.start T.point,Fin.cons [a] T.bridge⟩

structure Indexed (T : Track d l) (G : List (Arc d))
    (js : List (Journey d)) (x y : Config d) : Prop where
  enum : List.ofFn T.visit = js
  first : T.point 0 = x
  last : T.point (Fin.last l) = y
  start : ∀ k, (T.visit k).start = T.point k.castSucc
  cross : ∀ k, Run G (T.visit k).finish (T.bridge k) (T.point k.succ)
  short : ∀ k, (T.bridge k).length ≤ 1

theorem singleton (G : List (Arc d)) (F : Journey d) :
    (one F).Indexed G [F] F.start F.finish := by
  refine ⟨by simp [one,List.ofFn_succ],rfl,rfl,?_,?_,?_⟩
  · intro k;fin_cases k;rfl
  · intro k;fin_cases k;exact Run.nil _
  · intro k;exact Nat.zero_le _

theorem Indexed.push {a : Arc d} (h : T.Indexed G js x y) (ha : a ∈ G) (hf : a.Fires F.finish x) :
    (T.push F a).Indexed G (F::js) F.start y := by
  refine ⟨?_,rfl,?_,?_,?_,?_⟩
  · simp [Track.push,List.ofFn_succ,h.enum]
  · change Fin.cons (α := fun _ => Config d) F.start T.point (Fin.last l).succ = y
    rw [Fin.cons_succ,h.last]
  · intro k
    cases k using Fin.cases with
    | zero => rfl
    | succ j => simp [Track.push,Fin.castSucc_succ,h.start]
  · intro k
    cases k using Fin.cases with
    | zero =>
      simp only [Track.push,Fin.cons_zero,Fin.cons_succ,h.first]
      exact Run.single ha hf
    | succ j => simpa only [Track.push,Fin.cons_succ] using h.cross j
  · intro k
    cases k using Fin.cases with
    | zero => exact le_rfl
    | succ j => simpa only [Track.push,Fin.cons_succ] using h.short j

theorem index (h : Itinerary js bs x w y) (hb : bs ⊆ G) :
    ∃ l, ∃ T : Track d l, T.Indexed G js x y := by
  induction h with
  | last => exact ⟨_,_,singleton _ _⟩
  | step hf _ ih =>
    obtain ⟨ha,hb⟩ := List.cons_subset.mp hb
    obtain ⟨_,_,hi⟩ := ih hb
    exact ⟨_,_,hi.push ha hf⟩

end Track
end VASS.Ordinary.Raw.Terminal
