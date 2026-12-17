import Proofs.Upper.MarkSchedule.Gaps

/-! Between isolated gaps, every remaining run of gaps uses a strictly smaller label alphabet. -/

namespace VASS.Linear.Greedy.Marks

variable {X A I : Type} {mark : X → Finset A} {label : A → List X → I} {a : A}
    {k h n j r m b : ℕ} {w u v t : List X} {x : X} {gs hs : List (List X)}
    {S : Finset I} {D : Finset A}

def Lower (mark : X → Finset A) (label : A → List X → I) (D : Finset A)
    (a : A) (k n : ℕ) :=
  ∀ u, Only mark D u → Absent mark a u → Schedule mark label k u n

def Shorter (mark : X → Finset A) (label : A → List X → I) (D : Finset A)
    (a : A) (k b : ℕ) (S : Finset I) :=
  ∀ S', S' ⊂ S → ∀ us, Ready mark D a us → Uses (label a) S' us →
    Schedule mark label k us.flatten b

theorem fragments (hh : Lower mark label D a k n) (hb : n+1 ≤ b)
    (h : Shorter mark label D a k b S)
    (hg : Ready mark D a gs) (hf : Fragments (label a) S j gs) :
    Schedule mark label k gs.flatten ((2*j+1)*b) := by
  induction hf with
  | @last us hu =>
    obtain ⟨S',hlt,h₁⟩ := hu
    simpa using h S' hlt us hg h₁
  | @cons us g vs i hu _ ih =>
    obtain ⟨S',hlt,h₁⟩ := hu
    have left := h S' hlt us (hg.part (List.subset_append_left ..)) h₁
    have hc : g ∈ us++g::vs := by simp
    have mid := (on_gap (hg.1 _ hc) (hg.2.gap hc) hh).widen hb
    have right := ih (hg.part fun _ hm => List.mem_append_right _ (List.mem_cons_of_mem _ hm))
    rw [List.flatten_append,List.flatten_cons]
    exact (left.join (mid.join right)).widen (by
      rw [show 2*(i+1)+1 = 2+(2*i+1) by omega,Nat.add_mul 2 (2*i+1)]; omega)

end VASS.Linear.Greedy.Marks
