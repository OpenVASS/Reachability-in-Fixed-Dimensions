import Proofs.Upper.RankPass.Answer
import Proofs.Upper.MixedPair.Step
import Proofs.Upper.CarryBands.Price

/-! The scans precede the joint call on lower ranks. Every failure,
including a late failure at an original visit, is paid by the same
entry bound. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Linear Linear.Ordered Linear.Grouping

variable {d r b t L X N w n a k : ℕ} {top : Bool} {P : Journey d → Prop} {s : Chain d}
  {e : Entry} {u : Tree d (Job d)} {j : Job d}

theorem step (a b : ℕ) :
    ∃ c, ∀ {d r k t L n X w : ℕ} {top : Bool} {P : Journey d → Prop}
      {s : Chain d} {e : Entry}, 2 ≤ k → Paced top r k a → Lower r k t →
      (top = true → d = r+2) → 0 < L → d ≤ L → Bounded L s.first → Bounded L s.last →
      d ≤ n → e.cap ≤ n → w ≤ n → Live top r b t L P s e X w →
      ∃ Y ≤ scanPrice c k n X, Answer P s L Y ∨ ∃ v < w, Live top r b t L P s e Y v := by
  classical
  obtain ⟨z,hz⟩ := task_step
  have f := elementary_start (id : ℕ → ℕ)
  obtain ⟨q,hq⟩ := ((f.add f).elementary b).pair ((((f.add f).add f).add f).elementary z)
  obtain ⟨p,hp⟩ := (f.elementary q).add (f.elementary q)
  obtain ⟨c,hc⟩ := scanPrice.after a p
  refine ⟨c,?_⟩
  rintro d r k t L n X w top P s e hk scan lower mode pos dim first last hd he' hw
    ⟨hl,ht,he,u,hu,hs,rfl⟩
  have dx := dim.trans hl
  let J := u.items.get
  let I := {i : Fin u.items.length // (J i).tier ≠ .original}
  have valid (i : I) := hu.good (J i.val) (List.get_mem _ i.val)
  have count : Fintype.card I ≤ n := (Fintype.card_subtype_le _).trans
    ((Fintype.card_fin _).le.trans ((count_le u e X).trans hw))
  let N := scanPrice a k n X
  let Q := elementary q N
  have hx : X ≤ N := (Nat.le_add_left ..).trans (scanPrice.ge ..)
  have hQ : N ≤ Q := (Nat.le_add_right N q).trans (elementary_ge q N)
  have maxQ : Q+Q ≤ scanPrice c k n X := (hp N).trans (hc k n X hk)
  by_cases ch : ∃ i ∈ u.items, (top = false → i.tier ≠ .original) ∧ Event r b P e X Q i
  · obtain ⟨i,hi,ho,ev⟩ := ch
    exact ⟨_,maxQ,.inr (change hl ht he hu hs hi ho (hx.trans hQ) ev)⟩
  have job (i : I) := hz (U := N) P (J i.val) e dx he (valid i).1 i.property
  rcases scan P e (fun i : I => J i.val) mode dx hd he he' count (fun i => i.property) valid
    with ⟨i,low⟩ | ⟨i,drop⟩ | ⟨M,hM,hN,full⟩
  · have ev : Event r b P e X N (J i.val) := .inl ⟨i.property,low⟩
    exact (ch ⟨_,List.get_mem _ i.val,fun _ => i.property,ev.mono hQ⟩).elim
  · have h := (job i).1 drop
    have lim := (elementary_mono z (show X+N ≤ N+N+N+N by omega)).trans (hq N).2
    exact (ch ⟨_,List.get_mem _ i.val,fun _ => i.property,h.mono lim⟩).elim
  obtain ⟨K,hK,B,Y,hB,hY,hy,solve⟩ :=
    lower Job.visit u (lower_input pos dim first last hu hs hl hM)
  change K ≤ twoCalls k (max M t) at hK
  rw [max_eq_left (ht.trans hM)] at hK
  have hkn : K ≤ N := hK.trans hN
  have hinit := he.1.trans (he.2.2.2.trans hx)
  have hb := (elementary_mono b (Nat.add_le_add hinit hkn)).trans (hq N).1
  refine ⟨K,hkn.trans (hQ.trans ((Nat.le_add_right ..).trans maxQ)),.inl
    (attach pos hl he hu (hM.trans hB) hY hy (hx.trans hQ) hb solve ?_ ch)⟩
  intro i hi ho
  obtain ⟨l,rfl⟩ := List.mem_iff_get.mp hi
  let g : I := ⟨l,ho⟩
  rcases (job g).2 _ _ M N Y K (full g) (hB.trans hY) hK with ev | offer
  · have lim := (elementary_mono z (show X+N+K+N ≤ N+N+N+N by omega)).trans (hq N).2
    exact (ch ⟨_,List.get_mem _ l,fun _ => ho,ev.mono lim⟩).elim
  exact offer.more hB

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
