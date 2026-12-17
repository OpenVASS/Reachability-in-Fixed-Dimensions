import Proofs.Upper.FLInventory.Decode

namespace VASS.Ordinary.Travel.Pricing.Inventory

variable {d L p r : ℕ} {J H : Type} {G w : List (Arc d)} {S : Finset (Fin d)}
    {x : Config d} {y : List (Arc (d+1))} {Q : Query d J} {E : H → Arc d → ℤ}

variable [Fintype H]

theorem lift_limited {I : Type} (A : I → Arc d → ℤ) (ha : Limited Q.graph A L) :
    Limited (encode Q E).graph (fun i => lift (A i)) L := by
  intro i e he
  rcases graph_cases he with ⟨a, ha', rfl⟩ | ⟨j, rfl⟩
  · simpa [lift] using ha i a ha'
  · simp [lift, (tag_pos j).ne']

theorem lift_updates (hg : BoundUpdates Q.graph L) :
    BoundUpdates (encode Q E).graph (L + Fintype.card H + 1) := by
  intro e he i
  rcases graph_cases he with ⟨a, ha, rfl⟩ | ⟨j, rfl⟩
  · cases i using Fin.cases with
    | zero => simp
    | succ i => rw [lift_change]; exact (hg a ha i).trans (by omega)
  · cases i using Fin.cases with
    | zero => rw [loop_tag]; exact (tag_bound j).trans (by omega)
    | succ i => simp

theorem lift_tests (hq : Limited Q.graph Q.test L) (hb : Limited Q.graph E L) :
    Limited (encode Q E).graph (encode Q E).test (L + Fintype.card H + 1) := by
  rintro (i | j) e he
  · exact (lift_limited (E := E) Q.test hq i e he).trans (by omega)
  · change (selector j e - lift (E j) e).natAbs ≤ _
    have h : (lift (E j) e).natAbs ≤ L := lift_limited (E := E) E hb j e he
    unfold selector
    split <;> omega

theorem encode_ready (hq : Q.Ready L) (hb : Limited Q.graph E L)
    (hn : ∀ j, 0 ≤ reading (E j) Q.word) :
    (encode Q E).Ready (L + Fintype.card H + 1) := by
  refine ⟨?_, lift_updates hq.updates, lift_tests hq.tests hb, accept_word hq.allowed hn⟩
  have h := hq.edges
  simp only [encode, List.length_append, List.length_map, Finset.length_toList,
    Finset.card_univ]
  omega

theorem inventory_encoding : InventoryEncoding := by
  intro d L J H inst Q E hq hb hn
  exact ⟨encode_ready hq hb hn, erase_word Q E, exact_count hn,
    fun {_} => lift_limited, fun _ => decode, fun _ _ => decode_substitute hn⟩

end VASS.Ordinary.Travel.Pricing.Inventory
