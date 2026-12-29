module

public import GSH.Mixed.Geom.Across

@[expose] public section

/-! The deep case of (13.9) from an actual shifted left and
a first break read through the protected right prefix. -/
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
variable {l r : List (Run α)} {y : Run α → Prior → D}
  {U : Panel K w T t} {a b c n n₂ d k q : Nat} {P : Pins K} {f : Line α}

theorem Straddle.follows (h : Straddle U a b)
    (text : t=K.project w T y) (right : Straight K w b n₂)
    (clean : CleanRun T R t i j U.run.q (atGap U.run a (K.coord w b)))
    (started : i≤K.coord w b) (reached : j≤K.coord w n₂) :
    j≤U.last := by
  apply Nat.le_of_not_gt
  intro earlier
  have := h.last
  have := h.after
  have enough : U.run.hi<n₂ := by
    have pos : b≤n₂ := by
      apply Nat.le_of_not_gt
      intro e
      have := K.coord_mono w (Nat.le_of_lt e)
      omega
    have := right.fix n₂ pos (Nat.le_refl _)
    omega
  have eq : U.last=K.coord w U.run.hi := by
    have := right.fix _ h.after (Nat.le_of_lt enough)
    omega
  have lit := clean.label (i:=U.last) (by omega) earlier
  rw [h.target] at lit
  have e := (right.read text h.after enough).2
  rw [←eq] at e
  rw [e] at lit
  have := right.live
  apply U.ok.run.support.ends (by omega)
  rw [lit]
  unfold atGap shift
  congr 1
  omega

theorem HighMeeting.left_phase (h : HighMeeting K w n a b n₂)
    (text : t=K.project w T y) (shifted : Shifted P w a F)
    (room : n+5*g.d≤a)
    (clean : CleanRun T R t i j q f)
    (past : i+2*g.d≤K.coord w b) (future : K.coord w b≤j) :
    q=F.q ∧ f=atGap F a (K.coord w b) := by
  have e := h.view text
  have := shifted.past
  have := shifted.live
  have := shifted.support.offset
  have := shifted.support.small
  have := clean.small
  have low := shifted_least shifted.support.support.primitive ((a:Int)-K.coord w b)
  have agree : f=atGap F a (K.coord w b) := by
    apply fine_wilf (l:=(K.coord w b:Int)-2*g.d) (r:=K.coord w b)
      clean.least.1 low.1 clean.least.2.1 low.2.1 (by omega)
    intro x lo hi
    let m := x.toNat+a-K.coord w b
    have atM : n≤m ∧ m<a ∧ x.toNat+a=K.coord w b+m ∧ F.lo≤m := by unfold m;omega
    have read := clean.label (i:=x.toNat) (by omega) (by omega)
    rw [e _ _ atM.1 atM.2.1 atM.2.2.1,shifted.support.support.letters _ (by omega)
      (by omega),Int.toNat_of_nonneg (by omega)] at read
    rw [←read]
    unfold shift
    congr 1
    omega
  exact ⟨Int.ofNat_inj.mp (Least.unique (a:=clean.least) (b:=low) agree),agree⟩

theorem HighMeeting.deep (h : HighMeeting K w n a b n₂)
    (text : A.text=K.project w T y) (shifted : Shifted P w a F)
    (west : P.lamp.clean (line R.letter w) a) (right : RightTest P w b)
    (room : n+5*g.d≤a) (site : A.line.site x) (live : x<A.stop)
    (probe : FirstBreak T R A.text (A.ruler.scalar x+k) j q f)
    (onset : F.lo+K.coord w b≤a+(A.ruler.scalar x+k)+5*g.d)
    (past : A.ruler.scalar x+k+20*g.d<K.coord w b)
    (future : K.coord w b+3*g.d≤j) (reached : j≤K.coord w n₂) :
    ∃ U : Panel K w T A.text, U.Actual y ∧ U.run=F ∧ Straddle U a b ∧
      Criterion U s (A.ruler.scalar x) k j q f ∧ (K.Q₀<q → a=b ∧ U.erased=0) := by
  obtain ⟨rfl,eq⟩ := h.left_phase text shifted room probe.toCleanRun (by omega) (by omega)
  subst f
  have clean := probe.sub (i:=K.coord w b-2*g.d) (j:=K.coord w b+3*g.d)
    (by omega) future
  obtain ⟨U,act,same,straddle,large⟩ := h.actual text shifted west right room clean
  subst F
  have endAt := straddle.follows text h.straight probe.toCleanRun (by omega) reached
  have := straddle.source
  have := U.geometry
  have := U.ok.run.offset
  have := U.ok.run.small
  exact ⟨U,act,rfl,straddle,Criterion.make site live probe (by omega)
    ⟨rfl,straddle.offset,by omega,by omega⟩,large⟩

end
end GSH.Mixed.Geom
