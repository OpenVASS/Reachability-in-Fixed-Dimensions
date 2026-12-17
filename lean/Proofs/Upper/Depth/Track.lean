import Proofs.Upper.Depth.Trace
import Statements.Depth
import Proofs.Upper.Graph.Paths
import Mathlib.Data.Fintype.BigOperators

/-! The small prefix keeps just the selected readings. Guard the
source of each step strictly below the threshold on those readings. -/

namespace VASS.Ordinary.Depth

variable {d V T : ℕ} {G : List (Arc d)} {Q : Finset ℕ} {S : Finset (Fin d)}
    {x y : Config d} {w : List (Arc d)}

abbrev View (S : Finset (Fin d)) := ℕ × (S → ℕ)

def view (S : Finset (Fin d)) (x : Config d) : View S := (x.pc,fun i => x.stock i)

def Step (G : List (Arc d)) (S : Finset (Fin d)) (T : ℕ)
    (p : View S) (a : Arc d) (r : View S) :=
  a ∈ G ∧ p.1 = a.src ∧ r.1 = a.dst ∧ (∀ i, p.2 i < T) ∧
    ∀ i : S, (r.2 i : ℤ) = p.2 i + a.change i

theorem step {a : Arc d} (ha : a ∈ G) (hf : a.Fires x y) (h : ∀ i ∈ S, x.stock i < T) :
    Step G S T (view S x) a (view S y) :=
  ⟨ha,hf.1,hf.2.1,fun i => h i i.property,fun i => hf.2.2 i⟩

theorem shorten {p r : View S} (h : Trace (Step G S T) p w r) (hb : DataBound G Q V) :
    ∃ u, Trace (Step G S T) p u r ∧ u.length ≤ Q.card*T^S.card := by
  have hc (z : Trace.Active (Step G S T)) : z.val.1 ∈ Q ∧ ∀ i, z.val.2 i < T := by
    obtain ⟨a,t,he,hs,_,ht,_⟩ := z.property
    exact ⟨hs.symm ▸ (hb a he).1,ht⟩
  let key : Trace.Active (Step G S T) → Q × (S → Fin T) :=
    fun z => (⟨_,(hc z).1⟩,fun i => ⟨_,(hc z).2 i⟩)
  have hi : Function.Injective key := by
    intro a b he
    apply Subtype.ext
    exact Prod.ext (congrArg (fun z => z.1.val) he)
      (funext fun i => congrArg (fun z => (z.2 i).val) he)
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin]
    using h.trim key hi

theorem empty_trace (h : Run G x w y) :
    Trace (Step G ∅ 0) (view ∅ x) w (view ∅ y) := by
  induction h with
  | nil => exact .nil _
  | cons ha hf _ ih => exact .cons (step ha hf (by simp)) ih

end VASS.Ordinary.Depth
