import Proofs.Transducer.Loops

/-!
Compilation of numerical reductions. For a nested bounded sum the same
code is executed at every index. Its uniform running time is obtained by
allowing all indices up to the bound in the input family.
-/

namespace VASS.Printer

open Function Bounds Numerical

variable {k : ℕ} {X : Type} {V : (X → ℕ) → Prop} {f a : X → ℕ}

def Access (V : (X → ℕ) → Prop) (A : X → Stack) : Prop :=
  ∀ f, V f → ∃ i : ℕ, ∀ x, (A x)[i]? = some (f x)

def Calculates (hk : 3 ≤ k) (V : (X → ℕ) → Prop) (A : X → Stack)
    (f : X → ℕ) (p : Code) : Prop :=
  ∀ {Y : Type} (u : Y → X) (s : Y → ℕ),
    (∀ g, V g → Small hk s (g ∘ u)) →
    ∃ t : Y → ℕ, Small hk s t ∧
      ∀ y, Pure p (t y) (0::A (u y)) (f (u y)::A (u y))

def bindIndex (A : X → Stack) : X × ℕ → Stack := fun z => z.2::A z.1

theorem access_index {A : X → Stack} (h : Access V A) :
    Access (index V) (bindIndex A) := by
  rintro _ (rfl | ⟨f,hf,rfl⟩)
  · exact ⟨0,fun _ => rfl⟩
  · obtain ⟨i,e⟩ := h f hf
    exact ⟨i+1,fun z => e z.1⟩

theorem calculate (hk : 3 ≤ k) (h : Eval k V f a) (A : X → Stack)
    (ha : Access V A) : ∃ p, Calculates hk V A f p := by
  induction h with
  | @var X V f e =>
    obtain ⟨i,hi⟩ := ha f e
    refine ⟨fetch i,?_⟩
    intro Y u s hv
    exact ⟨_,((Within.const 5).mul (hv f e)).add (.const 2),
      fun y => fetch_run _ _ i (hi _)⟩
  | const n =>
    refine ⟨literal n,?_⟩
    intro Y u s _
    exact ⟨_,.const (1+n),fun _ => literal_run _ _⟩
  | @op X V o f g a b h e ih ie =>
    obtain ⟨p,hp⟩ := ih A ha
    obtain ⟨q,hq⟩ := ie A ha
    refine ⟨p ;;ₚ .fresh (bypass q ;;ₚ binary o),?_⟩
    intro Y u s hv
    obtain ⟨t,ht,hr⟩ := hp u s hv
    obtain ⟨t',ht',hr'⟩ := hq u s hv
    have hc := cost_small o (h.bounds hk u s hv).1 (e.bounds hk u s hv).1
    exact ⟨_,ht.add (ht'.add hc),
      fun y => (hr y).seq (((hr' y).bypass.seq (binary_run _ _ _ _)).fresh)⟩
  | @pred X V f a h ih =>
    obtain ⟨p,hp⟩ := ih A ha
    refine ⟨p ;;ₚ hierarchy (k-1),?_⟩
    intro Y u s hv
    obtain ⟨t,ht,hr⟩ := hp u s hv
    have hc := budget_small (k-1) (small_pred hk (h.bounds hk u s hv).1)
    exact ⟨_,ht.add hc,fun y => (hr y).seq (hierarchy_run _ _ _ _ le_rfl)⟩
  | @total X V n a f b h e ih ie =>
    obtain ⟨p,hp⟩ := ih A ha
    obtain ⟨q,hq⟩ := ie _ (access_index ha)
    refine ⟨p ;;ₚ sumCode q,?_⟩
    intro Y u s hv
    obtain ⟨t,ht,hr⟩ := hp u s hv
    have hn := (h.bounds hk u s hv).1
    have hf := ((h.total e).bounds hk u s hv).1
    let shift : Y × ℕ → X × ℕ := fun z => (u z.1,min z.2 (n (u z.1)))
    have hx : ∀ g, index V g → Small hk (s ∘ Prod.fst) (g ∘ shift) := by
      rintro _ (rfl | ⟨g,hg,rfl⟩)
      · exact (small_comp hk hn Prod.fst).lower fun _ => min_le_right _ _
      · exact small_comp hk (hv g hg) Prod.fst
    obtain ⟨tb,⟨j,hj⟩,hb⟩ := hq shift (s ∘ Prod.fst) hx
    have hj' : Small hk s (fun y => pad k j (s y)) := ⟨j,fun _ => le_rfl⟩
    refine ⟨_,ht.add (sum_cost_small hn hf hj'),fun y => (hr y).seq ?_⟩
    apply sum_run _ _ (fun i => f (u y,i))
    intro i hi
    change i < n (u y) at hi
    have he := (hb (y,i)).more (hj (y,i))
    simpa only [shift,bindIndex,min_eq_left hi.le,Function.comp_apply] using he

end VASS.Printer
