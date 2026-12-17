import Proofs.Upper.TileEdits.Placement

/-! An action on r copies substitutes one return at one occurrence
and deletes the other r-1, independently of the orders of their arcs. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset
open scoped Classical

variable {d k h t b p q r L M R B H m n : ℕ} {S T : Finset (Fin d)}
    {G u v w y z : List (Arc d)} {a : Arc d} {x x' : Row d} {i : Fin d}
    {s s' s₁ s₂ : Multiset (Pattern d)} {e : Pattern d}
    {A : Action d} {as : List (Action d)}

def Action.tasks (A : Action d) : Multiset (Task d) :=
  ⟨A.pattern,A.replacement⟩ ::ₘ Multiset.replicate (A.copiesUsed-1) ⟨A.pattern,[]⟩

theorem Action.Valid.targets (ha : A.Valid G S) : A.tasks.map Task.target = need A := by
  have hh : (A.copiesUsed-1)+1 = A.copiesUsed := Nat.sub_add_cancel ha.1
  simp only [tasks,need,Multiset.map_cons,Multiset.map_replicate,← Multiset.replicate_succ,hh]

theorem Action.Valid.sound (ha : A.Valid G S) : ∀ t ∈ A.tasks, t.valid G S := by
  intro t ht
  rcases Multiset.mem_cons.mp ht with rfl|he
  · exact ha.2.1
  have h := (Multiset.mem_replicate.mp he).2
  subst t
  exact Return.empty _ _ (fun _ _ => Int.natCast_nonneg _)

theorem Action.Valid.letters (ha : A.Valid G S) :
    A.tasks.bind Task.old = A.tasks.bind Task.extra + A.erased := by
  have eq : (A.tasks.map Task.target).bind Pattern.letters = A.tasks.bind Task.old :=
    Multiset.bind_map ..
  rw [← eq,ha.targets,need,repeat_bind,← ha.2.2,← Multiset.coe_add]
  simp only [tasks,Multiset.cons_bind,repeat_bind,Task.extra,Multiset.coe_nil,smul_zero,add_zero]

def assign (as : List (Action d)) := (as : Multiset (Action d)).bind Action.tasks

theorem assign_targets (ha : ∀ a ∈ as, a.Valid G S) :
    (assign as).map Task.target = demand as := by
  rw [assign,demand,Multiset.map_bind]
  exact Multiset.bind_congr fun a h => (ha a (Multiset.mem_coe.mp h)).targets

theorem assign_sound (ha : ∀ a ∈ as, a.Valid G S) : ∀ t ∈ assign as, t.valid G S := by
  intro t ht
  obtain ⟨a,he,hm⟩ := Multiset.mem_bind.mp ht
  exact (ha _ (Multiset.mem_coe.mp he)).sound t hm

theorem assign_letters (ha : ∀ a ∈ as, a.Valid G S) :
    (assign as).bind Task.old =
      (assign as).bind Task.extra + (as.flatMap Action.erased : Multiset (Arc d)) := by
  rw [assign,Multiset.bind_assoc,Multiset.bind_assoc,← Multiset.coe_bind,← Multiset.bind_add]
  exact Multiset.bind_congr fun a h => (ha a (Multiset.mem_coe.mp h)).letters

end VASS.Ordinary.Travel.Pricing.Tiles
