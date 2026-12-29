module

public import GSH.Periods.Genuine
public import GSH.Survey.Route

@[expose] public section

/-! An arithmetic probe selects its short period from the
finite record of breaks. -/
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

structure Sample (A M X : Type) (s : GSH.Sites.Scale) (g : RawScale) where
  seed : Seed s g
  file : Survey.Report A M X

namespace Sample
variable (d : Sample A M X s g)

def fromSite := d.seed.1.val
def pitch := d.seed.2.val+1
def old := unfoldAt d.pitch d.file.literal
def letters : High.Line A := fun x => (d.file.literal x).1

theorem range : d.fromSite≤s.R ∧ 0<d.pitch ∧ d.pitch≤g.d :=
  ⟨Nat.le_of_lt_succ d.seed.1.isLt,Nat.succ_pos _,d.seed.2.isLt⟩

theorem same {d e : Sample A M X s g} (start : d.fromSite=e.fromSite) (per : d.pitch=e.pitch)
    (file : d.file=e.file) : d=e := by
  have p : d.seed=e.seed := Prod.ext (Fin.ext start) (Fin.ext (Nat.succ.inj per))
  cases d; cases e
  simp_all

end Sample

variable {d₀ d₁ : Sample A M X s g}

structure Eligible (input : Input A M X s g) (b len : Nat) (d : Sample A M X s g) : Prop where
  start : d.fromSite=b
  found : input.all d.seed.1 d.seed.2=some d.file
  length : b+len≤d.file.width
  least : Least d.pitch d.old

def select (input : Input A M X s g) (b len : Nat) :=
  if h : ∃ d, Eligible input b len d then some h.choose else none

theorem selected (h : select input b len=some d₀) : Eligible input b len d₀ := by
  unfold select at h
  split at h
  next e => exact Option.some.inj h ▸ e.choose_spec
  contradiction

structure Match (T : Action A M V) (R : Raw A g)
    (t : Tape A M Y g.d) (i b len q r : Nat) (f : High.Line A) : Prop where
  long : i+b+len≤r
  run : Broken T R t (i+b) r q f

theorem detected (v : Eligible (J.input n cap m t i) b len d₀) (fit : g.d≤n) :
    ∃ r f, Match T R t i b len d₀.pitch r f ∧
      d₀.file=J.item n cap m b d₀.pitch t i r ∧ d₀.old=High.shift f r := by
  have good := v.found
  change J.report n cap m d₀.fromSite d₀.pitch t i=some d₀.file at good
  rw [v.start] at good
  obtain ⟨r,dep,e⟩ := (J.read n cap m).mp good
  have wide : d₀.pitch≤n := Nat.le_trans d₀.range.2.2 fit
  have eq : d₀.old=phase T R t r d₀.pitch n := by rw [Sample.old,←e];rfl
  have yes := genuine dep d₀.range.2.2 wide (eq ▸ v.least)
  have := dep.size
  have h := v.length
  rw [←e] at h
  simp only [Reading.item] at h
  exact ⟨r,_,⟨by omega,yes⟩,e.symm,eq.trans (recovered yes wide)⟩

end
end GSH.Periods
