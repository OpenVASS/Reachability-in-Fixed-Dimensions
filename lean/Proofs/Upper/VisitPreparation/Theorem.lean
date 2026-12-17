import Proofs.Upper.VisitPreparation.Append

/-! HR §3.2. Adjust the internal matching pools before
working with the common cone and its outside credit. -/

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

theorem Economical.total (h : Economical V T x p α K) (hw : α ≤ β)
    (hr : Roof T x p β) : travel Finset.univ p ≤ K*β :=
  h T (Finset.Subset.refl _) rfl [] p [] (by simp) β hw (by simpa)

theorem improve_visit (hc : PriceAt c) (hm : Market G A V J D E.first b)
    (hg : Run G A.start A.word A.finish) (hP : P ≤ D)
    (he : E.Valid G A) (hb : E.last+1 ≤ b)
    (hp : Ledger.Paid T x E.moves) (hα : 0 < α) :
    ∃ q, Improves G A E.letter T T x E.first (E.last+1) E.moves q ∧
      Economical V T x q α (price c D) := by
  obtain ⟨p,hcut,hco⟩ := AtCuts.fill hg he.source he.order
  have him : Market G A V E.letter D E.first (E.last+1) := by
    refine ⟨hm.dim,hP.trans (Nat.le_succ _),hm.updates,hm.small,
      hm.graphs.sub le_rfl hb,?_⟩
    intro i ha hi z hz
    exact ⟨(hm.offers i ha (hi.trans_le hb) z hz).1,he.include_moves i ha
      (Nat.le_of_lt_succ hi) z hz⟩
  obtain ⟨q,⟨hq,hpay,hb',hfix⟩,_,hec⟩ := hc G A V E.letter T T x p α him
    (Finset.Subset.refl _) hcut (paid_coarsen hco hp) hα
  exact ⟨q,⟨hq,hpay,(exact_budget _ hco.preserves).trans hb',
    fun i hi => (hfix i hi).trans (congrFun hco.total i)⟩,hec rfl⟩

theorem prepare_at (hc : PriceAt c) : PrepareAt c := by
  intro d B P D a b G A V I T x cs s hm hg hP hv hs hp hpos
  induction hv generalizing x with
  | nil a =>
    refine ⟨[],[],.nil,⟨.nil _,hp,exact_budget _ (.refl _),fun _ _ => rfl⟩,?_⟩
    intro R hr he u m v hu W hw hh
    simp at hu
    obtain ⟨rfl,rfl,rfl⟩ := hu
    simp [travel,mass]
  | @cons E b cs he hv ih =>
    rw [moves_cons] at hp
    obtain ⟨q,⟨hq,hpay,hbudget,hfix⟩,hq'⟩ :=
      improve_visit hc hm hg hP he hv.le hp.first hpos
    have ho : Budget I E.moves q := ⟨hs _ List.mem_cons_self _ hbudget.1,hbudget.2⟩
    have hz : Ledger.Paid T (x+q.sum) (moves cs) :=
      hp.last.mono (fun i hi => by rw [Pi.add_apply,Pi.add_apply,hfix i hi])
    obtain ⟨ds,p,hc',⟨hcuts,hpaid,hb,hend⟩,hec⟩ := ih (x+q.sum)
      (hm.sub (he.order.trans (Nat.le_succ _)) le_rfl)
      (fun _ hf => hs _ (List.mem_cons_of_mem _ hf)) hz
    refine ⟨Retain.replace E q::ds,_,hc'.cons hbudget
      (fun i hi => by rw [Pi.sub_apply,hfix i hi,sub_self]),
      ⟨hq.append hcuts,hpay.append hpaid,combine_budgets ho hb,?_⟩,?_⟩
    · intro i hi
      change (q++moves ds).sum i = (E.moves++moves cs).sum i
      rw [List.sum_append,List.sum_append,Pi.add_apply,Pi.add_apply,hfix i hi,hend i hi]
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact hq'.append hec hpos.le

theorem visit_preparation : VisitPreparation := by
  rintro ⟨c,hc⟩
  exact ⟨c,prepare_at hc⟩

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
