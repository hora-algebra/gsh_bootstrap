module

public import GSH.Mixed.Causal

@[expose] public section

/-!
Installing a completed port state can reopen the middle of an
older episode. Its actual cache is then read from the restored
finite entry, independently of the fresh-cursor cache. Freezing
an offer as below changes neither its decision nor its output.
An ordinary cursor still uses its genuine incoming cache.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot
open GSH.Pay GSH.Control GSH.Beacon PacketSpec Avoider Cold
open scoped Classical
noncomputable section
variable {K U : Type}

def prefill (L : Limits) (a : Tape K) (e : Offer K U) : Offer K U :=
  if e.span=0 then e else
    {e with span := L.d, newer := e.incoming L a}

theorem prefill_mode (L : Limits) (a : Tape K) (e : Offer K U) :
    (prefill L a e).command=e.command := by unfold prefill;split <;> rfl

theorem prefill_exact (L : Limits) (a b : Tape K) (e : Offer K U) :
    (prefill L a e).run L b=e.run L a := by
  unfold prefill
  split
  · rename_i z
    unfold Offer.run
    rw [z]
    have r (c : Tape K) :
        e.command.act L 0 c=if e.command.mode=.terminalV then
          some (.stop (e.command.give none)) else none := by
      unfold Receipt.act
      cases eq : e.command.mode <;> simp [Mode.ready]
    rw [r,r]
  · rename_i n
    have h : L.d>0 := Nat.lt_trans L.age L.window
    let w : Offer K U := {e with span := L.d,newer := e.incoming L a}
    have exactCache : w.incoming L b=e.incoming L a := by
      funext i
      unfold Offer.incoming
      simp only [w,Tape.cut,Tape.advance,Offer.incoming]
      have := Register.width L e.command.mode
      split <;> first | rfl | split <;> first | rfl | omega

    change w.run L b=_
    unfold Offer.run
    rw [exactCache]
    have ready (c : Tape K) :
        e.command.mode.ready L L.d c=e.command.mode.ready L e.span c := by
      have pos := Nat.pos_of_ne_zero n
      cases e.command.mode <;> simp [Mode.ready,h,pos]
    change e.command.act L L.d _=e.command.act L e.span _
    unfold Receipt.act
    rw [ready]

variable {α M D : Type} {d : Nat}

/-- The remaining suffix of an ordered closing is itself
a through-hard word. No seal may have been crossed. -/
theorem ending {u v : Geom.Tape α M D d} (n : 0<v.length) (h : Geom.Tape.Through (u++v)) :
    Geom.Tape.Through v := by
  obtain ⟨p,i,k,z,e,c,w⟩ := h
  rcases List.append_eq_append_iff.mp e with ⟨t,a,b⟩|⟨t,a,b⟩
  · have : Geom.Tape.seals t=0 := by
      rw [a,Geom.Tape.seals_append] at c;omega
    exact ⟨_,_,_,_,b,this,w⟩
  have x := congrArg List.length b
  simp at x
  have nil : t=[] := List.eq_nil_of_length_eq_zero (by omega)
  subst t
  exact ⟨[],_,_,_,by simpa using b.symm,rfl,w⟩

end
end GSH.Mixed.Hot

