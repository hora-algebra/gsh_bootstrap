module

public import GSH.Mixed.RealChoice
public import GSH.Mix.Tally

@[expose] public section

/-!
Copying an old replacement history. A nontrivial role distinction
is retained at small age. All three moduli are transferred to the
new origin, including those of arbitrary earlier artificial rows.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {p : Param} {q x y z : Int} {e n k t : Nat}
    {h h' : Replacement p} {f g : Field p}
    {U : Beacon.Tables p} {m : Message p}

namespace Archive

def moved (x y : Int) (f : Field p) : Field p := ⟨f.row.shift (y-x),f.always⟩

def localField (y : Int) (r : Beacon.Past p) : Field p :=
  ⟨⟨r.kind,(Position.store p r.ref).shift y⟩,false⟩

theorem base (u : Channels p) (a : Forecast.Address) :
    (Position.store p a).address=u.table.shift 0 a := by
  have i := congrArg Forecast.Address.single (Position.relative u a.single 0)
  have j := congrArg Forecast.Address.opposite (Position.relative u a.opposite 0)
  have k := congrArg Forecast.Address.binary (Position.relative u a.binary 0)
  rw [Int.sub_zero] at i j k
  unfold Position.store Position.address Forecast.Table.shift
  simp only [Forecast.Address.mk.injEq]
  exact ⟨i,j,k⟩

theorem previous (z : Beacon.Future p) :
    U.channel.table.signed (moved x y f).row.reveal (U.channel.table.offer y z) ↔
    U.channel.table.signed f.row.reveal (U.channel.table.offer x z) := by
  have s := U.channel.table.moved f.row.reveal (U.channel.table.offer x z) (y-x)
  rw [Forecast.Table.offer_twice,show x+(y-x)=y by omega] at s
  simpa only [moved,Row.shifted U.channel] using s

theorem fresh (r : Beacon.Past p) (z : Beacon.Future p) :
    U.channel.table.signed (localField y r).row.reveal (U.channel.table.offer y z) ↔
    Beacon.Signed U r z := by
  have s := U.channel.table.moved r.row z y
  simp only [localField,Row.reveal,Position.shifted U.channel,base U.channel,
    Forecast.Table.shift_twice,Int.zero_add]
  exact s

theorem retained_zero : retained h 0 f ↔ f.always ∧ h.dedicated=some f.row := by
  simp [retained]

theorem small_zero (h : Replacement p) : Mix.Small (retained h 0) 1 := by
  apply Mix.Small.unique
  intro a b ha hb
  obtain ⟨a,r⟩ := a
  obtain ⟨b,s⟩ := b
  simp only [retained_zero] at ha hb
  have : a=b := Option.some.inj (ha.2.symm.trans hb.2)
  rw [Field.mk.injEq]
  exact ⟨this,ha.1.trans hb.1.symm⟩

theorem small (h : Replacement p) (e : Nat) : Mix.Small (retained h e) 100 := by
  cases e with
  | zero => exact (small_zero h).mono (by decide)
  | succ n =>
    by_cases l : n<capacity p
    · have a : Mix.Small (fun _ : Fin 100 => True) 100 := by
        have nums : Mix.Small (fun i : Nat => i<100) 100 :=
          ⟨List.range _,by simp,fun _ h => List.mem_range.mpr h⟩
        exact nums.inverse Fin.val (fun i _ => i.isLt) (fun _ _ _ _ h => Fin.ext h)
      have b := a.bind (n:=1) (r:=fun i f => h.rows (⟨n,l⟩,i)=some f)
        (fun _ _ => .unique fun _ _ h k => Option.some.inj (h.symm.trans k))
      apply (b.mono (by decide)).implies

      rintro f (⟨⟨⟨j,_⟩,i⟩,a,u⟩|⟨e,_⟩)
      · have : j=n := by simpa using (Nat.succ.inj u).symm
        subst j;exact ⟨i,trivial,a⟩
      contradiction
    apply Mix.Small.empty
    rintro f (⟨i,_,u⟩|⟨e,_⟩)
    · exact l (by have := i.1.isLt;omega)
    contradiction

end Archive
end
end GSH.Mixed.Cold
