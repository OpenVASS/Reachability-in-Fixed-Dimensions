import Proofs.Upper.FLInventory.Walk

namespace VASS.Ordinary.Travel.Pricing.Inventory

variable {d L p r : ℕ} {J H : Type} {G w : List (Arc d)} {S : Finset (Fin d)}
    {x : Config d} {y : List (Arc (d+1))} {Q : Query d J} {E : H → Arc d → ℤ}

variable [Fintype H]

theorem guard_lift (i : Fin d) (hi : i ∈ S) : i.succ ∈ liftGuard S :=
  Finset.mem_image.mpr ⟨i, hi, rfl⟩

theorem start_lift (i : Fin d) :
    Raw.Terminal.marking (liftBase x) i.succ = Raw.Terminal.marking x i := by
  simp [Raw.Terminal.marking, liftBase]

theorem return_iff (hy : Walk (encode Q E).graph Q.base.pc y Q.base.pc) :
    Return (encode Q E).graph (liftGuard Q.guard) (liftGuard Q.guard)
      (Raw.Terminal.marking (liftBase Q.base)) Q.base.pc y ↔
    Return Q.graph Q.guard Q.guard (Raw.Terminal.marking Q.base) Q.base.pc (erase y) := by
  have h := walk_edges hy
  have initial_edges (u v : List (Arc (d+1))) (eq : y = u ++ v) :
      u ⊆ (encode Q E).graph := by
    intro e he
    apply h
    rw [eq]
    exact List.mem_append_left _ he
  constructor
  · intro hr
    refine ⟨walk_erase hy, ?_, ?_⟩
    · intro u v he i hi
      obtain ⟨a, b, eq, rfl, _⟩ := erase_split y u v he
      have hl := hr.legal _ _ eq _ (guard_lift _ hi)
      rwa [start_lift, effect_erase (initial_edges a b eq)] at hl
    · intro i hi
      rw [← effect_erase h]
      exact hr.zero _ (guard_lift _ hi)
  · intro hr
    refine ⟨hy, ?_, ?_⟩
    · intro u v he i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      rw [start_lift, effect_erase (initial_edges u v he)]
      exact hr.legal _ _ (by rw [he, erase_append]) _ hj
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      rw [effect_erase h]
      exact hr.zero _ hj

theorem exact_count (hn : ∀ j, 0 ≤ reading (E j) Q.word) (j : H) :
    reading (selector j) (encode Q E).word = reading (E j) Q.word := by
  change reading (selector j) (Q.word.map liftArc ++
    loops d Q.base.pc (fun h => (reading (E h) Q.word).toNat)) = _
  rw [read_append, selector_lift, zero_add, selector_loops, Int.toNat_of_nonneg (hn j)]

theorem accept_word (hq : Q.accepts Q.word) (hn : ∀ j, 0 ≤ reading (E j) Q.word) :
    (encode Q E).accepts (encode Q E).word := by
  constructor
  · have hw : Walk (encode Q E).graph Q.base.pc (encode Q E).word Q.base.pc :=
      walk_extend hq.1.trace (walk_loops _)
    apply (return_iff hw).mpr
    rw [erase_word]
    exact hq.1
  · rintro (i | j)
    · change 0 ≤ reading (lift (Q.test i)) (encode Q E).word
      rw [reading_lift, erase_word]
      exact hq.2 i
    · change 0 ≤ reading (fun e => selector j e - lift (E j) e) (encode Q E).word
      rw [read_diff, reading_lift, erase_word, exact_count hn, sub_self]

theorem decode (h : (encode Q E).accepts y) :
    Q.accepts (erase y) ∧ ∀ j, reading (E j) (erase y) ≤ reading (selector j) y := by
  refine ⟨⟨(return_iff h.1.trace).mp h.1, ?_⟩, ?_⟩
  · intro i
    rw [← reading_lift]
    exact h.2 (.inl i)
  · intro j
    have hh : 0 ≤ reading (fun e => selector j e - lift (E j) e) y := h.2 (.inr j)
    rw [read_diff, reading_lift] at hh
    exact sub_nonneg.mp hh

theorem decode_substitute (hn : ∀ j, 0 ≤ reading (E j) Q.word)
    (h : (encode Q E).substitute r y) :
    Q.substitute r (erase y) ∧ ∀ j, reading (E j) (erase y) ≤ r * reading (E j) Q.word := by
  obtain ⟨ha, u, hu⟩ := h
  obtain ⟨hd, hc⟩ := decode ha
  refine ⟨⟨hd, erase u, ?_⟩, fun j => (hc j).trans ?_⟩
  · simpa only [erase_word] using erase_substitute _ _ _ _ hu
  · simpa only [exact_count hn] using selector_sub j hu

end VASS.Ordinary.Travel.Pricing.Inventory
