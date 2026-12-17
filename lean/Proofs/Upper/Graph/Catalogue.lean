import Proofs.Upper.Graph.Components

/-! A uniform inventory of actual simple-cycle effects. No dependence
on the price coefficients or the storage capacity enters the count. -/

namespace VASS.Ordinary

variable {d : ℕ}

def words (G : List (Arc d)) : ℕ → List (List (Arc d))
  | 0 => [[]]
  | n+1 => [] :: G.flatMap (fun a => (words G n).map (List.cons a))

theorem words_mem (G w : List (Arc d)) (n : ℕ) (hs : w ⊆ G) (he : w.length ≤ n) :
    w ∈ words G n := by
  induction n generalizing w with
  | zero =>
    have : w = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this,words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons a w =>
      obtain ⟨ha,hs⟩ := List.cons_subset.mp hs
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨a,ha,List.mem_map.mpr ⟨w,ih w hs (Nat.le_of_succ_le_succ he),rfl⟩⟩)

theorem words_length (G : List (Arc d)) (n : ℕ) : (words G n).length ≤ (G.length+1)^n := by
  have hl (H : List (Arc d)) (L : List (List (Arc d))) :
      (H.flatMap fun a => L.map (List.cons a)).length = H.length * L.length := by
    induction H with
    | nil => simp
    | cons a H ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
        Nat.succ_mul,Nat.add_comm]
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.length_cons,hl,pow_succ',Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.pow_pos (Nat.succ_pos _))

theorem Store.catalogue : Store.Catalogue := by
  classical
  intro d G
  let W := (words G G.length).filter fun w => decide (SimpleCycle G w)
  refine ⟨W.map effect,?_,?_,?_⟩
  · rw [List.length_map]
    exact (List.length_filter_le ..).trans (words_length ..)
  · intro v hv
    obtain ⟨w,hw,he⟩ := List.mem_map.mp hv
    exact ⟨w,of_decide_eq_true (List.mem_filter.mp hw).2,he⟩
  · intro f hn B H hs w hw
    have hp := simple_projection hn hs hw
    obtain ⟨p,he⟩ := hw.1
    refine ⟨List.mem_map.mpr ⟨w.map (project B),?_,projection B w⟩,cycle_zero hs he⟩
    exact List.mem_filter.mpr ⟨words_mem _ _ _ (project_walk hs he).subset hp.length_le,
      decide_eq_true hp⟩

end VASS.Ordinary
