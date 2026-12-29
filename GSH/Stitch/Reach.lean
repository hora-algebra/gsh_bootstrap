module

public import GSH.Stitch.Used

@[expose] public section

/-! A receiver on a strictly earlier support leaves a
well-formed tape through the next low header, excluding
that header itself. -/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Mixed Mixed.Geom Avoider

variable {A M V D : Type} {g : RawScale} {R : Raw A g} {K : Control R}
    {a b i j d : Nat} {F G H : Run A} {u v : Word A} {p q : Geom.Prior}
    {T : Action A M V}
    {l r l' r' : List (Run A)}
    {t t' : Geom.Tape A M D g.d}
    {y y' : Run A → Geom.Prior → D}
    {U : Panel K u T t} {V₁ : Panel K v T t'}

open Mixed.Cold
variable {I P : Type} {L : Nat} {query : Inquiry (Symbol A M D g.d) I V}
    {c : query.Reader} {ask : Wake.Request c P} {reading : c.Display}
    {y₀ : Run A → Geom.Prior → D × P}


namespace Wake

structure Before (L : Nat) (used past : Wire A M D P g.d) : Prop where
  append : used ++ past.drop used.length=past
  proper : Tape.WellFormed L (past.drop used.length)

theorem Before.initial {past : Wire A M D P g.d} (proper : Tape.WellFormed L past) :
    Before L [] past := ⟨rfl,proper⟩

theorem Before.of_append {past used next : Wire A M D P g.d}
    (eq : past=used++next) (proper : Tape.WellFormed L next) : Before L used past := by
  rw [eq]
  exact ⟨by rw [List.drop_left],by rwa [List.drop_left]⟩

theorem Before.rest {used past u v : Wire A M D P g.d} (ok : Before L used past)
    (joined : used++u=past++v) :
    u=past.drop used.length++v := by
  apply List.append_cancel_left (as:=used)
  rw [←List.append_assoc,ok.append]
  exact joined

end Wake

theorem Slice.reach (a : Slice K u F) (b : Slice K u G)
    (early : F.Before G) (small : L≤80*g.base)
    (T : Action A M V) (y₀ : Run A → Geom.Prior → D × P) :
    Wake.Before L (a.used T y₀) (b.left T y₀) := by
  obtain ⟨m,h⟩ := a.chain b early
  have valid := K.run_valid u
  rw [b.split] at valid
  have start := valid.split.1
  rw [h] at start
  rw [a.runs,Slice.left,Control.before,h,Control.interval_append]
  exact Wake.Before.of_append rfl ((start.split.2.interval_syntax T y₀).shorter small)

end
end GSH.Fixture

