import Statements.EvenIteration
import Proofs.Upper.EvenMachine.Arithmetic
import Proofs.Transducer.Evaluation
import Proofs.Upper.Padding

namespace VASS.Ordinary.EvenMachine

open Numerical Printer Bounds

theorem iteration_tests : IterationTests := by
  intro X V b i n hb hi hn
  replace hb : Computes 3 V b := hb
  replace hi : Computes 3 V i := hi
  replace hn : Computes 3 V n := hn
  have hd := remainder hi hb
  have hr := quotient hi hb
  have hz := Test.eq hd (.const 0)
  have hl := hn.add (.const 1)
  have hsum := hl.total ((hb.fst.pow .idx).mul hd.fst)
  exact ⟨hz.ite hl hn,hz.ite hr (((hb.pow hl).mul hr).add hsum)⟩

abbrev Elem {X : Type} (s f : X → ℕ) := Small (k := 3) le_rfl s f

theorem assign {X : Type} {V : (X → ℕ) → Prop} {f a : X → ℕ} (A : X → Stack)
    (s : X → ℕ) (hf : Computes 3 V f) (ha : Elem s a)
    (hA : Access V (fun x => a x :: A x)) (hv : ∀ g, V g → Elem s g) :
    ∃ p t, Elem s t ∧ ∀ x, Pure p (t x) (a x :: A x) (f x :: A x) := by
  obtain ⟨_,he⟩ := hf
  obtain ⟨p,hp⟩ := calculate le_rfl he _ hA
  obtain ⟨t,ht,hr⟩ := hp id s hv
  have hg := (he.bounds le_rfl id s hv).1
  exact ⟨.fresh (p ;;ₚ replaceArg),_,ht.add (replace_small hg ha),fun x =>
    ((hr x).seq (replace_run _ _ _)).fresh⟩

structure Frame where
  i : ℕ
  n : ℕ
  b : ℕ
  rest : Stack

namespace Frame

def vars (g : Frame → ℕ) := g = i ∨ g = n ∨ g = b
def size (f : Frame) := f.i + f.n + f.b

theorem small (g : Frame → ℕ) (h : vars g) : Elem size g := by
  refine ⟨0,fun f => ?_⟩
  change g f ≤ size f
  unfold size
  rcases h with rfl|rfl|rfl <;> omega

theorem values : Computes 3 vars (fun f => nextArg f.b f.i f.n) ∧
    Computes 3 vars (fun f => nextStack f.b f.i f.n) :=
  iteration_tests vars b i n (Computes.var (.inr (.inr rfl)))
    (Computes.var (.inl rfl)) (Computes.var (.inr (.inl rfl)))

theorem update_arg :
    ∃ p t, Elem size t ∧ ∀ f : Frame, Pure p (t f) (f.i :: f.n :: f.b :: f.rest)
      (f.i :: nextArg f.b f.i f.n :: f.b :: f.rest) := by
  have ha : Access vars (fun f => f.n :: f.i :: f.b :: f.rest) := by
    rintro _ (rfl|rfl|rfl)
    · exact ⟨1,fun _ => rfl⟩
    · exact ⟨0,fun _ => rfl⟩
    · exact ⟨2,fun _ => rfl⟩
  obtain ⟨p,t,ht,hp⟩ := assign _ size values.1 (small n (.inr (.inl rfl))) ha small
  exact ⟨.swap p,t,ht,fun f => (hp f).swap⟩

theorem update_stack :
    ∃ p t, Elem size t ∧ ∀ f : Frame, Pure p (t f) (f.i :: f.n :: f.b :: f.rest)
      (nextStack f.b f.i f.n :: f.n :: f.b :: f.rest) := by
  have ha : Access vars (fun f => f.i :: f.n :: f.b :: f.rest) := by
    rintro _ (rfl|rfl|rfl)
    · exact ⟨0,fun _ => rfl⟩
    · exact ⟨1,fun _ => rfl⟩
    · exact ⟨2,fun _ => rfl⟩
  exact assign _ size values.2 (small i (.inl rfl)) ha small

end Frame

end VASS.Ordinary.EvenMachine
