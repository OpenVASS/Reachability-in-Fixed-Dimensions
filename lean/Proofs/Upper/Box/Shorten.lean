import Statements.Bounded
import Proofs.Upper.Measure
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Find

/-! A shortest run visits no configuration twice. We count *all*
cut points, so the strict length estimate includes the empty path. -/

namespace VASS.Ordinary

variable {d : ℕ} {G : List (Arc d)} {w : List (Arc d)}
    {x y : Config d} {A : Instance d}

theorem Run.pc_lt (h : Run G x w y) (s : ℕ) (hx : x.pc < s)
    (he : ∀ a ∈ G, a.dst < s) : y.pc < s := by
  induction h with
  | nil => exact hx
  | cons ha hf _ ih => exact ih (hf.2.1.symm ▸ he _ ha)

theorem Run.position (h : Run G x w y) (i : ℕ) :
    ∃ z, Run G x (w.take i) z ∧ Run G z (w.drop i) y :=
  Run.cut (by rwa [List.take_append_drop])

theorem Reachable.shortest (ha : Reachable A) :
    ∃ w, Run A.graph A.source w A.target ∧
      ∀ u, Run A.graph A.source u A.target → w.length ≤ u.length := by
  classical
  have he : ∃ n, Short A n := by
    obtain ⟨w,hw⟩ := ha
    exact ⟨_,w,hw,le_rfl⟩
  obtain ⟨w,hw,hb⟩ := Nat.find_spec he
  exact ⟨w,hw,fun u hu => hb.trans (Nat.find_min' he ⟨u,hu,le_rfl⟩)⟩

theorem distinct_cuts (h : ∀ u, Run G x u y → w.length ≤ u.length)
    (z : Fin (w.length+1) → Config d)
    (hl : ∀ i : Fin (w.length+1), Run G x (w.take i) (z i))
    (hr : ∀ i : Fin (w.length+1), Run G (z i) (w.drop i) y) : Function.Injective z := by
  have hd (i j : Fin (w.length+1)) (e : z i = z j) : j.val ≤ i.val := by
    have h₁ := hl i
    rw [e] at h₁
    have he := h _ (h₁.append (hr j))
    rw [List.length_append,List.length_take,List.length_drop] at he
    omega
  exact fun i j e => Fin.ext (le_antisymm (hd j i e.symm) (hd i j e))

theorem count_configs {I : Type} [Fintype I] {n b : ℕ} (z : I → Config d)
    (hi : Function.Injective z) (hc : ∀ i, (z i).pc < n) (hh : ∀ i j, (z i).stock j ≤ b) :
    Fintype.card I ≤ n * (b+1)^d := by
  let key : I → Fin n × (Fin d → Fin (b+1)) :=
    fun i => (⟨_,hc i⟩,fun j => ⟨_,Nat.lt_succ_of_le (hh i j)⟩)
  have hin : Function.Injective key := by
    intro i j he
    apply hi
    exact Config.eq (congrArg (fun p => p.1.val) he)
      (fun k => congrArg (fun p => (p.2 k).val) he)
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective key hin

theorem Reachable.finite_box (ha : Reachable A) {b : ℕ}
    (h : ∀ u v y, Run A.graph A.source u y → Run A.graph y v A.target →
      ∀ i, y.stock i ≤ b) :
    ∃ w, Run A.graph A.source w A.target ∧ w.length < 2^A.size * (b+1)^d := by
  obtain ⟨w,hw,hm⟩ := ha.shortest
  choose z hl hr using fun i : Fin (w.length+1) => hw.position i.val
  have hp (i) := (hl i).pc_lt _ (A.endpoint_pc A.source_le) (fun _ he => A.dst_lt he)
  have hc := count_configs z (distinct_cuts hm z hl hr) hp (fun i => h _ _ _ (hl i) (hr i))
  rw [Fintype.card_fin] at hc
  exact ⟨w,hw,hc⟩

end VASS.Ordinary
