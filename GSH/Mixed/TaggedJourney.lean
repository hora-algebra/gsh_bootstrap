module

public import GSH.Mixed.Rolling
public import GSH.Mixed.Untagged

@[expose] public section

/-!
A proposed replacement writes administrative tags at both chart
ranks and at the landing. The last two can coincide, and writing
a redundant tag at an ordinary step never adds another visit.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall PacketSpec
open scoped Classical
noncomputable section
variable {α M V D : Type} {d g δ r i j k q m n N : Nat}
    {P Q : Line} {p : Param}
    {w v : Journal α M D d}


open Journal

theorem Journey.explicit (h : Hinge P m i j q)
    (a : Paid w i) (b : Paid w j) (c : Paid w q)
    (all : ∀ k, i<k → Paid w k → k=j ∨ k=q) :
    Journey P (route P w) m i j q := by
  have first : Attend (route P w) i := ⟨h.start.1,paid_site _ h.start a⟩
  have mid : Attend (route P w) j := ⟨h.pivot.1,paid_site _ h.pivot b⟩
  have last : Attend (route P w) q := ⟨h.finish.1,paid_site _ h.finish c⟩
  refine ⟨h,snip first mid (Nat.le_of_lt h.lt) ?_,snip mid last h.le ?_⟩
  · intro k low high p
    have := all _ low p
    have := h.le
    omega
  intro k low high p
  have := all _ (Nat.lt_trans h.lt low) p
  omega

theorem Canonical.end_tag {x : Tape α M D d} (a : Canonical x)
    (w : Journal α M D d) (i : Nat) :
    Paid (w++finish x) i ↔ Paid w i ∨ i=headAt w+headAt x ∧ 0<headAt x := by
  by_cases u : 0<headAt x
  · rw [a.tagged u, and_iff_left u]
  rcases a with rfl|⟨t,a,rfl⟩
  · simp [Journal.finish,u]
  rw [head_advance] at u
  exact False.elim (u (Nat.zero_lt_succ _))

variable {L : Nat} {s : GSH.Sites.Scale} {R₀ : RawScale}
  {T : Action α M V} {R : Raw α R₀} {C : Code α M}
  {F : Almanac T R s C L D} {π : Journal α M D R₀.d}
  {a b c y : Tape α M D R₀.d} {ρ : Recent p}

theorem Evidence.positions (h : Evidence F π ρ a b c y) (k : Nat) :
    Paid (attach (F.rebuild π ρ (a++b++c) y) y) k ↔
      Paid π k ∨ k=headAt π+headAt a ∨ k=headAt π+headAt (a++b) ∨
        k=headAt π+headAt (a++b++c) := by
  have l := h.2.2.2.2.1
  have r := h.2.2.2.2.2.1
  rw [head_advance] at r
  rw [attach,full,F.rebuild_yes h,h.2.2.1.end_tag,h.2.1.end_tag,
    h.1.end_tag]
  simp only [head_advance,finish_head]
  by_cases x : Paid π k <;> simp [x] <;> omega

theorem Evidence.journey (h : Evidence F π ρ a b c y) :
    Journey (F.line (erase (attach π (a++b++c++y))))
      (F.changed (attach (F.rebuild π ρ (a++b++c) y) y))
      p.hist (headAt π+headAt a) (headAt π+headAt (a++b))
      (headAt π+headAt (a++b++c)) := by
  have e : erase (attach (F.rebuild π ρ (a++b++c) y) y)=erase (attach π (a++b++c++y)) := by
    simp only [attach,erase_add,returns,F.erase_rebuild,List.append_assoc]
  rw [Almanac.changed,e]
  apply Journey.explicit h.2.2.2.2.hinge
  · exact (h.positions _).mpr (.inr (.inl rfl))
  · exact (h.positions _).mpr (.inr (.inr (.inl rfl)))
  · exact (h.positions _).mpr (.inr (.inr (.inr rfl)))
  intro k l w
  rw [h.positions] at w
  exact (w.resolve_left fun x => Nat.not_lt_of_ge x.bounds.2
    (Nat.lt_trans h.2.2.2.2.1 l)).resolve_left (Nat.ne_of_gt l)

end
end GSH.Mixed.Cold

