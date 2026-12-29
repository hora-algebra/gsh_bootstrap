module

public import GSH.Periods.Initial
public import GSH.Strip.Observe

@[expose] public section

/-! In the small terminal branch the two near tests have
their literal meanings all the way up to the first break. -/
set_option autoImplicit false
namespace GSH.Periods
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
variable {b a : Nat}
open Survey Mix.Period
variable {X : Type} {f f' : High.Line A} {j' b' q' r' len cap : Nat} {m : Int}
variable {J : Survey.Reading F X} {input : Input A M X s g}
variable {d₀ d₁ : Sample A M X s g}
open High Dispatch
variable {u₀ v₀ : Int} {h h' : High.Line A} {family : High.Family K.n}

theorem onsetRead_eq (u : Match T R t i b len q r f)
    (long : g.d≤len) (fit : b+g.d≤n) :
    onsetRead (pocket F n t i) k b q ↔ CleanRun T R t (i+k) r q f := by
  unfold onsetRead
  rw [phase_local u long fit]
  constructor
  · intro y
    refine ⟨u.run.run.least,u.run.run.small,?_⟩
    intro j l h
    by_cases cond : i+b≤j
    · exact u.run.run.read _ cond h
    have e := y (j-i) (by omega) (by omega)
    rw [Strip.seen_at (by omega),High.shift,←Int.natCast_add,Nat.add_sub_of_le (by omega)] at e
    exact e
  intro y a lo hi
  rw [Strip.seen_at (by omega),High.shift,←Int.natCast_add]
  exact y.read _ (by omega) (by have := u.long;omega)

def Permit (S : Dispatch.Station K P) (t : Tape A M Y g.d)
    (R : Raw A g) (i r q : Nat) (f : High.Line A) :=
  CleanRun T R t (i+onset S) r q f ∧ test S (localLine R t i) (High.shift f i)

theorem extra_iff (u : Match T R t i b len q r f)
    (long : g.d≤len) (fit : b+g.d≤n)
    (thin : cutoff S≤n) :
    extra S (pocket F n t i) b q ↔ Permit S t R i r q f := by
  rw [extra,Permit,onsetRead_eq u long fit,phase_local u long fit]
  exact and_congr_right fun _ => equivalent (literal thin) (fun _ _ _ => rfl)

end
end GSH.Periods
