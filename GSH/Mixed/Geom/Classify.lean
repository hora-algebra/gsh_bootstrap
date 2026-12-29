module

public import GSH.Mixed.Geom.SideOrder

@[expose] public section

/-! Complete exposure trichotomy of §20.2. On an actual high
meeting, every nonempty panel has both endpoints observable
on the left or both on the right, or is the single shared
long phase. The far exterior reach of observations is handled
separately. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)} {P : Pins K}

structure Crossing (P : Pins K) (U : Panel K w T t) (a b : Nat) : Prop where
  central : Central P w U.run a b
  crosses : Straddle U a b
  rigid : K.Q₀<U.run.q → a=b ∧ U.erased=0

theorem Crossing.unique (h : Crossing P U a b) (k : Crossing P Z a b)
    (left : U.Actual y) (right : Z.Actual y) : U=Z :=
  left.same_run right (h.central.unique k.central)

theorem Crossing.inside (h : Crossing P U a b) :
    U.start+K.pre≤K.coord w b ∧ K.coord w b+80*g.base≤U.stop := by
  have := K.wide
  have := K.scales
  have := g.positive
  have := U.geometry
  have := h.central.reach
  have := h.crosses.source
  have := h.crosses.destination
  have := Nat.le_mul_of_pos_right (2*K.pre) U.ok.run.positive
  have := Nat.le_mul_of_pos_right (88*g.base) U.ok.run.positive
  omega

theorem HighMeeting.classify (h : HighMeeting K w n a b n₂)
    (west : PriorShape P w a) (east : RightTest P w b) (safe : SignedRight K w b)
    (room : n+5*g.d≤a) (act : U.Actual y) (active : U.frame.kind≠.passive) :
    U.run.hi<a ∨ b<U.run.lo ∨ Crossing P U a b := by
  have := h.long
  have := h.live
  have actual : K.kind (U.run.count R)≠.passive := active
  rcases high_join h.phase (by omega) h.ordered h.pads h.left h.right with eq|⟨l,r,B,q,link⟩
  · subst b
    by_cases earlier : U.run.hi<a
    · exact Or.inl earlier
    by_cases later : a<U.run.lo
    · exact Or.inr (Or.inl later)
    have incident := U.ok.run.exposed (a:=a) (by omega) (by omega)
    have central := incident.central actual west east safe
    have shared := h.unpadded central.shifted act rfl room
    have := shared.length
    have := Nat.le_mul_of_pos_right U.erased U.ok.run.positive
    exact Or.inr (Or.inr ⟨central,shared,fun _ => ⟨rfl,by omega⟩⟩)
  have mem := (K.mem_runs w).mpr U.ok.run
  rw [link.order] at mem
  rcases List.mem_append.mp mem with prior|later
  · rcases List.mem_append.mp prior with earlier|middle
    · exact Or.inl (link.preceding actual earlier)
    obtain ⟨rfl,same⟩ := link.only actual safe middle
    have endAt : B.last R=b := link.last
    have incident : Exposed K w U.run a b := by
      rw [same,←link.first,←endAt]
      exact link.list.good.exposed
    have focus := incident.central actual west east safe
    obtain ⟨d,m,bare,short,inner⟩ := h.coverR
    have clean := link.protect bare short (by omega) (Nat.le_refl b)
    have text : t=K.project w T y := by obtain ⟨_,_,e⟩ := act;exact e.project
    obtain ⟨Z,k,z,trace⟩ := link.head text west east clean
    have move := act.same_run k (same.trans z.symm)
    subst Z
    rw [←endAt] at trace
    have aligned : U.run.Aligned R b := by
      rw [same,←endAt];exact link.list.good.last_aligned
    exact Or.inr (Or.inr ⟨focus,by rw [←link.first,←endAt];exact trace.straddle same,
      fun large => (Nat.not_le_of_gt large (focus.not_large aligned east)).elim⟩)
  exact Or.inr (Or.inl (link.following actual safe later))

end
end GSH.Mixed.Geom
