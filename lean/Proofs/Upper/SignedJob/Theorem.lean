import Proofs.Upper.SignedJob.Endpoints

/-! Collect the moves on all coordinates. A temporary opening
pays every finite prefix for the purpose of collecting terms.
The actual tested opening is recovered from the signed job. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Ledger Linear.Timeline Retain Matrix
open Linear.Grouping

variable {d n P D a b L h k B M : ℕ} {S : Positions d n P} {T R O U : Finset (Fin d)}
    {V : Space d} {G : List (Arc d)} {A : Chunk d} {I : Letter d P}
    {x y z : Stock d} {p q : List (Stock d)} {α β δ ε s : ℝ} {i : Fin d} {l : Fin n}
    {K H : Type} [Fintype K] [Fintype H]
    {t : K → Fin n} {w : K → List (Arc d)} {μ ν : K → ℝ}
    {e : K → Timeline.Step n (Fin d) (Charges d P)}
    {f : Fin n → Stock d} {u : List (Arc d)} {Q : Quote (Fin d) (Charges d P)}

theorem collect_all (ha : ∀ k, S.accepts (t k) (w k)) (hμ : 0 ≤ μ)
    (hb : usage (fun k => option S O T (t k) (w k)) μ ≤
      charges S.letter O (List.ofFn S.old)) :
    ∃ f, (∀ j, S.offers j (f j)) ∧ Full S t w μ f := by
  let U := (Finset.univ : Finset (Fin d))
  let e := fun k => S.step U (t k) (w k)
  let z : Stock d := fun i => ∑ k, |μ k * liftRow (effect (w k)) i|
  have hp : Plan (S.job U z 0) e μ := by
    refine ⟨fun k => ⟨w k,ha k,rfl⟩,hμ,?_,fun j => hb (.inl j)⟩
    intro h _ i
    have h₀ : (S.job U z 0).need h = 0 := by unfold Job.need; split <;> rfl
    rw [h₀,Pi.zero_apply,Job.stock]
    change 0 ≤ (∑ k, |μ k * liftRow (effect (w k)) i|) + _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro k _
    split
    · exact neg_le_iff_add_nonneg.mp (neg_le_abs _)
    simpa only [add_zero] using abs_nonneg (μ k * liftRow (effect (w k)) i)
  obtain ⟨f,hf,h⟩ := Retain.collect hp
  exact ⟨f,fun j => (hf j).1,h⟩

theorem realize (hp : Plan (problem S D O T x) e μ) :
    ∃ t w f, Realizes S D O T x e μ t w f := by
  choose w hw he using hp.legal
  let t := fun k => (e k).time
  have heq : e = fun k => option S O T (t k) (w k) := funext fun k => (he k).symm
  have hb := hp.fees
  rw [heq] at hb
  obtain ⟨f,hf,hr⟩ := collect_all (t := t) (w := w) (fun k => accepted (hw k)) hp.nonneg hb
  rw [hr.charges] at hb
  obtain ⟨hbudget,hfix⟩ := charges_le.mp hb
  have hstock (h) : (problem S D O T x).stock e μ h =
      mask T (x+((List.ofFn f).take h).sum) :=
    (congrArg (fun v => (problem S D O T x).stock v μ h) heq).trans (hr.stock D O T x h)
  refine ⟨t,w,f,hw,heq,hf,hbudget,?_,hfix,?_,hstock⟩
  · intro u hu i hi
    have h : u.length ≤ n := by simpa using hu.length_le
    have hc := hp.paid u.length h i
    have h₀ : (problem S D O T x).need u.length = 0 := by simp [Job.need,problem]
    rw [h₀,Pi.zero_apply,hstock,mask_at,if_pos hi] at hc
    obtain ⟨v,hv⟩ := hu
    rw [← hv,List.take_left] at hc
    exact hc
  intro j i
  exact hr.change j ⟨i,Finset.mem_univ _⟩

theorem signed_job : SignedJob := by
  intro d n P D S O T x hv hg hshort hp A
  refine ⟨?_,solvable hv hshort hp O,fun _ _ => realize⟩
  intro z hz
  obtain ⟨w,hw,he⟩ := hz
  rw [← he]
  exact option_bounded hg (accepted hw) O T

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
