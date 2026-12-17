import Proofs.Upper.Components.Prefix

namespace VASS.Ordinary

variable {d : ℕ} {G w u : List (Arc d)} {a : Arc d} {p q r : ℕ}
    {x y z : Config d} {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

namespace Itinerary

theorem start (h : Itinerary (J::js) bs x w y) : x = J.start := by
  cases h <;> rfl

theorem bridges (h : Itinerary js bs x w y) : bs ⊆ w := by
  induction h with
  | last => simp
  | step _ _ ih =>
    intro e he
    exact List.mem_append_right _ (List.cons_subset_cons _ ih he)

theorem length (h : Itinerary js bs x w y) : js.length = bs.length+1 := by
  induction h with
  | last => rfl
  | step _ _ ih => simp [ih]

theorem steps (h : Itinerary js bs x w y) :
    w.length = (js.map (fun J => J.word.length)).sum + bs.length := by
  induction h with
  | last => simp
  | step _ _ ih =>
    simp only [List.length_cons,List.length_append,List.map_cons,List.sum_cons,ih]
    omega

theorem run (h : Itinerary js bs x w y) (hj : ∀ J ∈ js, Run G J.start J.word J.finish)
    (hb : bs ⊆ G) : Run G x w y := by
  induction h with
  | last => exact hj _ List.mem_cons_self
  | step hf _ ih =>
    obtain ⟨ha,hb⟩ := List.cons_subset.mp hb
    exact (hj _ List.mem_cons_self).append
      (.cons ha hf (ih (fun _ h => hj _ (List.mem_cons_of_mem _ h)) hb))

end Itinerary

theorem transfer_subgraphs {ks : List (Journey d)}
    (h : List.Forall₂ (fun J K => J.graph = K.graph) js ks)
    (hg : ∀ J ∈ js, J.graph ⊆ G) : ∀ K ∈ ks, K.graph ⊆ G := by
  induction h with
  | nil => simp
  | cons he _ ih =>
    intro K hk
    rcases List.mem_cons.mp hk with rfl | hk
    · rw [← he];exact hg _ List.mem_cons_self
    · exact ih (fun _ h => hg _ (List.mem_cons_of_mem _ h)) K hk

theorem component_assembly : ComponentAssembly := by
  intro d G x y w u bs js ks h he hi hr
  have hg := transfer_subgraphs he (fun J hj => (h.slots J hj).sub)
  exact ⟨hi.run (fun K hk => (hr K hk).mono (hg K hk)) h.bridges,hi.steps⟩

end VASS.Ordinary
