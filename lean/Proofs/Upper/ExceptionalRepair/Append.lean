import Proofs.Upper.ExceptionalRepair.Segments

/-! A repair fixes the tested totals. The next piece can
therefore use the same tests and the same protection even
if an untested entry stock changes. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {D U K B : ℕ} {I : Letter d P} {J : Letter d B}
    {O : Finset (Fin d)} {p₀ p₁ q₀ q₁ : List (Stock d)}
variable {u v : ℕ → ℝ} {E₀ : Finset ℕ} {s : ℝ} {f : ℕ → ℕ}
    {good bad : Finset (Window d)} {w : Window d}
    {i₀ i₁ i₂ j₀ j₁ j₂ c₀ c₁ : ℕ} {u₀ v₀ : List (Stock d)}

theorem Pieces.rebase (hp : Pieces V T α x p n) (he : ∀ i ∈ T, x i = y i) :
    Pieces V T α y p n := by
  induction hp generalizing y with
  | nil => exact .nil _
  | @cons x u v k hu hh _ ih =>
    refine .cons hu ?_ (ih (fun i hi => by rw [Pi.add_apply,Pi.add_apply,he i hi]))
    rcases hh with hf|⟨R,hr,hf⟩
    · left
      intro R hr hq r hpre
      exact (hf R hr hq r hpre).trans (mass_le fun i hi => by
        rw [Pi.add_apply, Pi.add_apply,he i (hr hi)])
    right
    refine ⟨R,hr,?_⟩
    intro i hi
    rw [← he _ (Finset.mem_sdiff.mp hi).1]
    exact hf _ hi

theorem residual_add (T : Finset (Fin d)) (x y : Stock d) :
    travel T [x+y] ≤ travel T [x] + travel T [y] := by
  have h := Preserves.single [x,y]
  rw [List.sum_cons,List.sum_singleton] at h
  rw [← travel_append]
  exact mass_le (fun i _ => h.2 i)

theorem residual_compose (T : Finset (Fin d)) (x y z : Stock d) :
    travel T [x-z] ≤ travel T [x-y] + travel T [y-z] := by
  simpa only [sub_add_sub_cancel] using residual_add T (x-y) (y-z)

def Repairs (G : List (Arc d)) (A : Chunk d) (V : Space d) (I : Letter d P)
    (T : Finset (Fin d)) (x : Stock d) (p : List (Stock d)) (a b : ℕ)
    (α ε : ℝ) (n : ℕ) :=
  ∃ q, Improves G A I T T x a b p q ∧
    travel Finset.univ [p.sum-q.sum] ≤ ε ∧ Counted V T x q α n

namespace Repairs

theorem relax (h : Repairs G A V I T x p a b α ε n)
    (hε : ε ≤ δ) (hn : n ≤ k) : Repairs G A V I T x p a b α δ k := by
  obtain ⟨u,hu,hv,hp⟩ := h
  exact ⟨u,hu,hv.trans hε,hp.relax hn⟩

theorem unmodified (h : Counted V T x p α n)
    (hc : AtCuts G A a b p) (hp : Ledger.Paid T x p) :
    Repairs G A V I T x p a b α 0 n :=
  ⟨p,unchanged _ hc hp,(zero_single (fun _ _ => by simp)).le,h⟩

theorem append (h : Repairs G A V I T x p a b α ε n)
    (g : Repairs G A V I T (x+p.sum) q b c α δ k) :
    Repairs G A V I T x (p++q) a c α (ε+δ) (n+k) := by
  obtain ⟨u,⟨hu,hp,hb,he⟩,hc,hpieces⟩ := h
  obtain ⟨v,⟨hv,hq,hb',he'⟩,hc',m,hm,hv'⟩ := g
  have hshift : ∀ i ∈ T, (x+p.sum) i = (x+u.sum) i :=
    fun i hi => by rw [Pi.add_apply,Pi.add_apply,he i hi]
  refine ⟨u++v,⟨hu.append hv,hp.append (hq.mono (fun i hi => (hshift i hi).le)),
    combine_budgets hb hb',?_⟩,?_,hpieces.append ⟨m,hm,hv'.rebase hshift⟩⟩
  · intro i hi
    rw [List.sum_append,List.sum_append,Pi.add_apply,Pi.add_apply,he i hi,he' i hi]
  rw [List.sum_append,List.sum_append,add_sub_add_comm]
  exact (residual_add ..).trans (add_le_add hc hc')

end Repairs

def OnSegment (G : List (Arc d)) (A : Chunk d) (V : Space d) (I : Letter d P)
    (T : Finset (Fin d)) (x : Stock d) (p : List (Stock d)) (a i j : ℕ)
    (α ε : ℝ) (n : ℕ) :=
  Repairs G A V I T (x+(p.take i).sum) (segment p i j) (a+i) (a+j) α ε n

theorem OnSegment.append (h : OnSegment G A V I T x p a i j α ε n)
    (g : OnSegment G A V I T x p a j l α δ k) (hij : i ≤ j) (hjl : j ≤ l) :
    OnSegment G A V I T x p a i l α (ε+δ) (n+k) := by
  unfold OnSegment at *
  rw [← join_segment p hij hjl]
  apply h.append
  rwa [add_assoc,← List.sum_append,take_segment p hij]

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
