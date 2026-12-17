import Proofs.Upper.Gains.Orientation
import Proofs.Upper.SearchWork

/-! Convert integer multiplicities to a concrete list of simple cycles.
There is no connectivity hypothesis at this stage. -/

namespace VASS.Ordinary.Gain

variable {d m : ℕ} {G : List (Arc d)}

def inventory (L : Fin m → List (Arc d)) (x : Fin m → ℕ) :=
  (List.ofFn fun j => List.replicate (x j) (L j)).flatten

theorem member {L : Fin m → List (Arc d)} {x : Fin m → ℕ}
    {c : List (Arc d)} (h : c ∈ inventory L x) : ∃ j, c = L j := by
  obtain ⟨u,hu,hc⟩ := List.mem_flatten.mp h
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hu
  exact ⟨j,(List.mem_replicate.mp hc).2⟩

theorem effects (rev : Bool) (cs : List (List (Arc d))) (i : Fin d) :
    oriented rev (effect cs.flatten i) = (cs.map fun c => cycleRow rev c i).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatten_cons,effect_append,oriented_add,ih,List.map_cons,List.sum_cons]
    rfl

theorem read_inventory (rev : Bool) (L : Fin m → List (Arc d)) (x : Fin m → ℕ) (i : Fin d) :
    oriented rev (effect (inventory L x).flatten i) =
      Linear.read (fun j => cycleRow rev (L j) i) x := by
  rw [effects,inventory,List.map_flatten,List.sum_flatten,List.map_ofFn,List.map_ofFn,
    List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Function.comp_apply,List.map_replicate,List.sum_replicate,nsmul_eq_mul,mul_comm]

theorem count {L : Fin m → List (Arc d)} {x : Fin m → ℕ} {M : ℕ}
    (hx : Linear.Bounded M x) : (inventory L x).length ≤ m*M := by
  rw [inventory,List.length_flatten,List.map_ofFn,List.sum_ofFn]
  have he : ∑ j, x j ≤ ∑ _ : Fin m, M := Finset.sum_le_sum fun j _ => hx j
  simpa using he

theorem total {L : Fin m → List (Arc d)} {x : Fin m → ℕ} {M : ℕ}
    (hx : Linear.Bounded M x) (h : ∀ j, SimpleCycle G (L j)) :
    (inventory L x).flatten.length ≤ m*M*G.length := by
  rw [List.length_flatten]
  apply le_trans _ (Nat.mul_le_mul_right _ (count (L := L) hx))
  apply list_budget
  intro c hc
  obtain ⟨j,rfl⟩ := member hc
  exact (h j).length_le

end VASS.Ordinary.Gain
