module

public import GSH.Periods.Criterion

@[expose] public section

/-! The phase at the launch site can be evaluated from the
beginning of the probe. Its index need never be transported
back from the far end as an unbounded integer. -/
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

def localPhase (v : Pocket A M) (b q : Nat) : High.Line A :=
  fun j => v.line (b+((j-b:Int)%q))

def localLine (R : Raw A g) (t : Tape A M Y g.d) (i : Nat) :=
  High.shift (High.line R.letter (letters t)) i

theorem phase_local (u : Match T R t i b len q r f) (long : g.d≤len) (fit : b+g.d≤n) :
    localPhase (pocket F n t i) b q=High.shift f i := by
  funext x
  have pos : (0:Int)<q := u.run.run.least.1
  let y := (x-b:Int)%q
  have h : 0≤y := Int.emod_nonneg _ (by omega)
  have l : y<q := Int.emod_lt_of_pos _ pos
  have a := u.long
  have b₀ := u.run.run.small
  let j := i+b+y.toNat
  have e : (j:Int)=i+(b+y:Int) := by unfold j;omega
  have h₁ := u.run.run.label (i:=j) (by omega) (by omega)
  unfold localPhase High.shift
  rw [pocket_letter F (by omega) (by omega),←e,h₁]
  apply u.run.run.least.2.1.value
  rw [e,show i+x=(i:Int)+(b+(x-b:Int)) by omega]
  exact Mix.Residues.congr_add rfl (Mix.Residues.congr_add rfl (Int.emod_emod _ _))

theorem literal (fit : cutoff S≤n) :
    Same 0 (cutoff S) (pocket F n t i).line (localLine R t i) :=
  fun _ l h => pocket_letter F (by omega) (by omega)

def onsetRead (v : Pocket A M) (k b q : Nat) :=
  ∀ a : Nat, k≤a → a<b → v.seen a=(localPhase v b q a,none)

def extra (S : Dispatch.Station K P) (v : Pocket A M) (b q : Nat) :=
  onsetRead v (onset S) b q ∧ test S v.line (localPhase v b q)

end
end GSH.Periods
