module

public import GSH.Mixed.Hot

@[expose] public section

/-!
Progress and product splitting for the actual chronological
engine. No success certificates or activation assumptions are
needed for these two properties.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot.Rules
open GSH.Pay GSH.Avoider GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {α M D P U I K V : Type} {d : Nat}
variable (F : Rules α M D P U I K V d) {T : Action α M V}
variable {s : State α M D P U d} {i : I}

theorem pos (ok : (F.board s).valid i) :
    0<(F.page s).pos i ∧ (F.page s).pos i≤s.front.length := by
  refine ⟨ok.2.1,?_⟩
  simpa only [Wire.bare_length] using ok.2.2.1

theorem ends (ok : (F.board s).valid i) (term : (F.page s).ends i) :
    (F.page s).pos i=s.front.length ∧ 0<Geom.Tape.seals s.unread := by
  have e := ok.2.2.2
  rw [ite_eq_left term] at e
  have t := e.2.count
  rw [Wire.bare_seals] at t
  have a := congrArg Geom.Tape.seals s.combined
  rw [Geom.Tape.seals_append,t] at a
  exact ⟨by simpa only [Wire.bare_length] using e.1,by omega⟩

theorem consumed (ok : (F.board s).valid i) (u : U) :
    (F.later s i u).unread=s.unread.drop ((F.page s).pos i) := by
  unfold later
  split
  next h =>
    have e := (F.ends ok h).1
    rw [e]
    exact (by rw [show (F.past s).unread=s.rest from rfl]
              conv => rhs; rw [←s.combined,List.drop_left])
  next => rfl

theorem outcome (ok : (F.board s).valid i) (a : Tape K) {v : GSH.Pay.Answer K (State α M D P U d)}
    (run : (((F.engine T).board s).action i).run F.limits a=some v) :
    ((F.engine T).resume v).state.unread=s.unread.drop ((F.page s).pos i) := by

  change (((F.board s).action i).rename (F.later s i)).run F.limits a=some v at run
  rw [Offer.rename_run] at run
  obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp run
  cases z <;> exact F.consumed ok _

theorem valid (laws : Laws T) : (F.engine T).Valid T := by
  constructor
  · intro b
    simp only [Engine.Proper,engine,fallback]
    by_cases h : Geom.Tape.seals b.unread=0
    · rw [ite_eq_left h,(State.all h).1]
    · rw [ite_eq_right h]
      exact ⟨State.after (Nat.pos_of_ne_zero h),Geom.Tape.split_prod laws _⟩
  · rintro ⟨b,a⟩ i v _ ok run
    have eq := F.outcome (T:=T) (s:=b) (i:=i) ok a run
    have lo := F.pos (s:=b) (i:=i) ok
    have bound := b.part
    change ((F.engine T).resume v).state.unread.length<b.unread.length ∧
        T.mul (Geom.Tape.prod T (b.unread.take ((F.page b).pos i)))
          (Geom.Tape.prod T ((F.engine T).resume v).state.unread)=Geom.Tape.prod T b.unread
    rw [eq,List.length_drop,←Geom.Tape.prod_append laws,List.take_append_drop]
    exact ⟨by omega,rfl⟩

end
end GSH.Mixed.Hot.Rules
