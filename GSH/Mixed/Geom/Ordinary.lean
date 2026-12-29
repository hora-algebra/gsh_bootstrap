module

public import GSH.Mixed.Geom.FinitePeriod
public import GSH.Mixed.Geom.Spelling

@[expose] public section

/-! The ordinary center is the last aligned gap of the unique
primitive extension. A phase function covariant under displacement
is needed only to compare this to alignment in another coordinate
system, never in computing the intrinsic chart. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section
variable {α M : Type} {g : RawScale} {s : GSH.Sites.Scale} {R : Raw α g}
  {f f' : Nat → Decorated α M} {b b' n p q j : Nat} {h : Line α}

def OffsetCovariant (R : Raw α g) : Prop :=
  ∀ {q : Nat} {h : Line α}, q ≤ g.d → Least q h → ∀ z : Int,
    (R.phase q (shift h z) : Int)%q = ((R.phase q h:Int)-z)%q

def residue (R : Raw α g) (q : Nat) (h : Line α) :=
  ((-(R.phase q h : Int)) % q).toNat

theorem residue_small (R : Raw α g) (a : Least q h) : residue R q h < q := by
  have := Int.emod_lt_of_pos (-(R.phase q h : Int)) a.1
  have := a.1
  unfold residue
  omega

theorem OffsetCovariant.residue_eq (a : OffsetCovariant R) (small : q≤g.d)
    (t : Least q h) {z : Int} (last : j<q)
    (direct : (z-j)%q = (R.phase q h:Int)%q) :
    residue R q (shift h z)=j := by
  have e := a small t z
  have eq : (R.phase q (shift h z):Int)%q = (-(j:Int))%q := by
    rw [e,Int.sub_emod,←direct,←Int.sub_emod,show z-j-z= -(j:Int) by omega]
  unfold residue
  rw [show -(R.phase q (shift h z):Int)=0-(R.phase q (shift h z):Int) by omega,
    Int.sub_emod,eq,←Int.sub_emod,show 0- -(j:Int)=(j:Int) by omega,
    Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_natCast]

def underlying (f : Nat → Decorated α M) (i : Nat) := (f i).1

theorem Here.view (h : Here s f b) (size : s.g=g.d+1) :
    ∃ q z, View g.d (underlying f) b (100*s.R) q z := by
  obtain ⟨p,pos,small,run,_⟩ := h.gap.last
  exact View.of_period h.gap.wide pos (show p ≤ g.d by omega)
    (fun i l r => congrArg Prod.fst (run i l r))

def ordinaryOffset (R : Raw α g) (f : Nat → Decorated α M) (b n : Nat) :=
  if e : ∃ q z, View g.d (underlying f) b n q z then
    residue R e.choose e.choose_spec.choose else 0

theorem ordinary_eq (one : View g.d (underlying f) b n q h)
    (wide : 2*g.d ≤ n) : ordinaryOffset R f b n = residue R q h := by
  unfold ordinaryOffset
  split
  next e =>
    obtain ⟨pEq,hEq⟩ := View.unique e.choose_spec.choose_spec one wide
    rw [hEq,pEq]
  next e => exact (e ⟨q,h,one⟩).elim

theorem ordinary_small (R : Raw α g) (f : Nat → Decorated α M) (b n : Nat) :
    ordinaryOffset R f b n ≤ g.d := by
  unfold ordinaryOffset
  split
  next e =>
    have a := e.choose_spec.choose_spec
    exact Nat.le_trans (Nat.le_of_lt (residue_small R a.primitive)) a.small
  next _ => exact Nat.zero_le _

theorem ordinary_agree (one : View g.d (underlying f) b n q h)
    (wide : 2*g.d ≤ n) (eq : ∀ i, i<n → f (b-n+i)=f' (b'-n+i)) :
    ordinaryOffset R f b n = ordinaryOffset R f' b' n := by
  have two : View g.d (underlying f') b' n q h :=
    one.congr fun i hi => congrArg Prod.fst (eq i hi)
  rw [ordinary_eq one wide,ordinary_eq two wide]

theorem ordinary_actual (a : OffsetCovariant R) (small : q≤g.d)
    (t : Least q h) {z : Int} (last : j<q)
    (direct : (z-j)%q = (R.phase q h:Int)%q)
    (wide : 2*g.d ≤ n)
    (same : ∀ i, i<n → (f (b-n+i)).1 = h (z+((i:Int)-n))) :
    ordinaryOffset R f b n = j := by
  have view : View g.d (underlying f) b n q (shift h z) :=
    ⟨small,shifted_least t z,fun i hi => (same i hi).symm⟩
  rw [ordinary_eq view wide,a.residue_eq small t last direct]

end
end GSH.Mixed.Geom
