import Statements.Committed
import Proofs.Upper.Blocks.Cover

namespace VASS.Ordinary.Travel

open Linear Linear.Ordered

variable {d n p q K E L M B V T N : ℕ} {G w b : List (Arc d)}
  {W F : Finset (Fin d)} {x : Row d} {v : Stock d} {P : Pool d n}
variable {R A : ℕ} {r u t : List (Arc d)} {cs ds : List (List (Arc d))}

namespace Reclaim

/-- Pull the part containing the one extra term to the front.
This argument also applies when the term was present already. -/
theorem discard {α : Type} (f : α → Fin d → ℤ) (a : α) (l : List α)
    (hm : ∀ b ∈ a::l, ∀ i, (f b i).natAbs ≤ M)
    (hz : ∀ i, ((a::l).map fun b => f b i).sum = 0) :
    ∃ u v, l.Perm (u++v) ∧ u.length ≤ chunkSize d M ∧
      ∀ i, (v.map fun b => f b i).sum = 0 := by
  classical
  obtain ⟨ps,hp,hs⟩ := zero_sum_partition _ _ _ hm hz
  obtain ⟨g,hg,ha⟩ := List.mem_flatten.mp (hp.subset List.mem_cons_self)
  let ys := ps.erase g
  have he := (List.perm_cons_erase hg).flatten
  rw [List.flatten_cons] at he
  have hu := List.perm_cons_erase ha
  have he' := (hp.trans he).trans (hu.append (List.Perm.refl ys.flatten))
  rw [List.cons_append] at he'
  refine ⟨_,ys.flatten,he'.cons_inv,?_,?_⟩
  · have := (hs g hg).1
    have hv := hu.length_eq
    rw [List.length_cons] at hv
    omega
  · have H : ∀ b ∈ ys, ∀ i, (b.map fun a => f a i).sum = 0 :=
      fun b hb => (hs b (List.erase_subset hb)).2
    generalize ys = t at H ⊢
    induction t with
    | nil => simp
    | cons x t ih =>
      intro i
      rw [List.flatten_cons,List.map_append,List.sum_append,H x List.mem_cons_self i,
        zero_add]
      exact ih (fun _ ht => H _ (List.mem_cons_of_mem _ ht)) i

end Reclaim
end VASS.Ordinary.Travel
