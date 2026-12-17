import Proofs.Upper.OuterGroups.High

/-! A group is charged only at its last covered cut. A lower visit
consumes one position without any charge to the next rank. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Chain Linear Linear.Ordered Linear.Grouping

variable {d l r L P M R E B U K X Y : ℕ} {F Z : Journey d}
  {A : Middle d} {T : Track d l} {I : Panel d l r} {H : Space d}
  {G w u v : List (Arc d)} {x y z : Config d} {f : Row d}
  {C : Finset (Stock d)} {S : Finset (Fin l)} {J V W : Finset (Fin d)}
  {s t : Chain d} {g : Fin l → Row d} {ρ : Fin l → Journey.Representatives d}

structure Plan (T : Track d l) (H : Space d) (ρ : Fin l → Journey.Representatives d)
    (g : Fin l → Row d) (C : Finset (Stock d)) (P U B : ℕ) (S : Finset (Fin l)) : Prop where
  route : Journey.Route T.visit H ρ g C (P*P) U B
  groups : Groups H C (fun k => Journey.effects (T.visit k).graph) g S
  product : ∀ i ∈ S, Journey.GroupProduct T.visit H ρ g (P*P) U B i
  cover : ∀ k, (∃ i ∈ S, k ∈ band H g i) ∨ (T.visit k).Shrunk H (P*P) U B

noncomputable def pending (S : Finset (Fin l)) (H : Space d) (g : Fin l → Row d) (n : ℕ) := by
  classical
  exact S.filter fun i => ∃ k ∈ band H g i, n ≤ k.val

theorem mem_pending {i : Fin l} {n : ℕ} :
    i ∈ pending S H g n ↔ i ∈ S ∧ ∃ k ∈ band H g i, n ≤ k.val := by
  classical
  exact Finset.mem_filter

theorem pending_anti {m n : ℕ} (h : m ≤ n) : pending S H g n ⊆ pending S H g m := by
  intro i hi
  obtain ⟨hs,k,hk,he⟩ := mem_pending.mp hi
  exact mem_pending.mpr ⟨hs,k,hk,h.trans he⟩

theorem last_member {i k : Fin l} (hi : i ∈ S) (hk : k ∈ band H g i) :
    ∃ b, k ≤ b ∧ b ∈ band H g i ∧
      (pending S H g (b.val+1)).card < (pending S H g k.val).card := by
  classical
  let D := Finset.univ.filter fun j => j ∈ band H g i
  have hd (j : Fin l) : j ∈ D ↔ j ∈ band H g i := by simp [D]
  have hn : D.Nonempty := ⟨k,(hd _).mpr hk⟩
  let b := D.max' hn
  have hmax (j) (hj : j ∈ band H g i) : j ≤ b := D.le_max' _ ((hd _).mpr hj)
  have hkb : k ≤ b := hmax _ hk
  refine ⟨b,hkb,(hd _).mp (D.max'_mem hn),Finset.card_lt_card ⟨pending_anti ?_,?_⟩⟩
  · exact Nat.le_succ_of_le hkb
  · intro hs
    obtain ⟨_,j,hj,hlt⟩ := mem_pending.mp (hs (mem_pending.mpr ⟨hi,k,hk,le_rfl⟩))
    exact Nat.not_succ_le_self _ (hlt.trans (hmax _ hj))

theorem Plan.next (h : Plan T H ρ g C P U B S)
    (ht : T.Realizes F.graph x w y H P) (hf : Framed F H L) (hk : cost d L P U B ≤ K)
    (a : Fin l) :
    ∃ b, a ≤ b ∧ ∃ Z, Ready H K (.visit Z) ∧
      (Chain.visit Z).Represents F.graph (T.visit a).start (T.visit b).finish ∧
      above (dimension H - 1) (.visit Z) + (pending S H g (b.val+1)).card ≤
        (pending S H g a.val).card := by
  rcases h.cover a with ⟨i,hi,ha⟩|ha
  · obtain ⟨b,hab,hb,hpay⟩ := last_member hi ha
    obtain ⟨Z,hz,hr⟩ := band_visit ht hf h.route h.groups hi (h.product i hi) hab ha hb hk
    refine ⟨b,hab,Z,hz,hr,?_⟩
    rw [above]
    split <;> omega
  · obtain ⟨Z,hz,hr,he⟩ := lower_visit (ht.run a) (ht.sub a) (ht.length a)
      (ht.updates a) ha ((Nat.le_add_right ..).trans hk)
    refine ⟨a,le_rfl,Z,hz,hr,?_⟩
    rw [he,zero_add]
    exact Finset.card_le_card (pending_anti (Nat.le_succ _))

theorem Plan.suffix (h : Plan T H ρ g C P U B S)
    (ht : T.Realizes F.graph x w y H P) (hf : Framed F H L) (hl : LocalBound F P)
    (hk : cost d L P U B ≤ K) (n : ℕ) (a : Fin l) (hn : l ≤ a.val+n) :
    ∃ s, Replacement F.graph (T.visit a).start y H K (2*n) (pending S H g a.val).card s := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    obtain ⟨b,hab,Z,hz,hr,hpay⟩ := h.next ht hf hk a
    have hp : P ≤ K := by unfold cost at hk; omega
    obtain ⟨hb,hb'⟩ := bridge (H := H) (ht.cross b) (ht.short b)
      (show BoundUpdates F.graph K from fun _ he i => (hl.1 _ he i).trans hp)
    let s := (Chain.visit Z).join (.bridge (T.visit b).finish.stock (T.point b.succ).stock)
    have hs : Ready H K s := ⟨hr.last.trans hb'.first.symm,hz,hb⟩
    have he : s.Represents F.graph (T.visit a).start (T.point b.succ) := Chain.bind hr hb'
    have hsize : s.size = 2 := rfl
    have hcount : above (dimension H - 1) s = above (dimension H - 1) (.visit Z) := rfl
    by_cases hlast : b.val+1 = l
    · have hend : T.point b.succ = y := (congrArg T.point (Fin.ext hlast)).trans ht.last
      rw [hend] at he
      exact ⟨s,hs,he,by omega,by omega⟩
    · let c : Fin l := ⟨b.val+1,by omega⟩
      have hnext : T.point b.succ = (T.visit c).start := (ht.start c).symm
      rw [hnext] at he
      obtain ⟨t,ht'⟩ := ih c (by change l ≤ b.val+1+n; omega)
      refine ⟨s.join t,⟨he.last.trans ht'.represents.first.symm,hs,ht'.ready⟩,
        Chain.bind he ht'.represents,?_,?_⟩
      · rw [Chain.size,hsize]
        have := ht'.leaves
        omega
      · rw [above,hcount]
        exact (Nat.add_le_add_left ht'.high _).trans hpay

theorem Plan.assemble (h : Plan T H ρ g C P U B S)
    (ht : T.Realizes F.graph x w y H P) (hf : Framed F H L) (hl : LocalBound F P)
    (hk : cost d L P U B ≤ K) :
    ∃ s, Replacement F.graph x y H K (2*l) (C.card.choose (dimension H - 1) + 2) s := by
  let a : Fin l := ⟨0,ht.pos⟩
  have he : (T.visit a).start = x := (ht.start a).trans ht.first
  obtain ⟨s,hs⟩ := h.suffix ht hf hl hk l a (Nat.le_add_left ..)
  rw [he] at hs
  have hsub : pending S H g a.val ⊆ S := fun _ hi => (mem_pending.mp hi).1
  exact ⟨s,hs.ready,hs.represents,hs.leaves,
    hs.high.trans ((Finset.card_le_card hsub).trans h.groups.count)⟩

end VASS.Ordinary.Raw.Terminal.Outer
