module

public import GSH.Ledger.Impose

@[expose] public section

/-!
A projection at an unshifted suffix can be inserted into
the uncompressed lower block. The artificial upper digits
are all zero.
-/
set_option autoImplicit false
namespace GSH.Ledger
open Stages LowPulse Reservoir Pack
variable {k c : Nat} {δ : Int} {E U : Fin 2 → Type} {D : Demand 2}
    {a : Ready E D δ k c} {H G C : Type} {p : LowPulse.Keys a H G C}
    {r : Payload a U}

noncomputable section
open Classical
namespace Layout
variable (L : Layout p r)
    {x y z : L.Piece} {t u : a.T} {f : Form} {w v i j : Int}

def blank : Form := ⟨0,0,0,0,0,0⟩

theorem blank_ok : blank.Box L.sizes := by
  exact ⟨⟨Int.le_refl _,L.sizes.gp⟩,⟨Int.le_refl _,L.sizes.ap⟩,
    ⟨Int.le_refl _,L.sizes.rp⟩,⟨Int.le_refl _,L.sizes.hp⟩,
    ⟨Int.le_refl _,L.sizes.pp⟩,⟨Int.le_refl _,by change (0:Int)<100; decide⟩⟩

def frame (v : Int) : Form :=
  ⟨(L.projection v).addr,(L.projection v).active,(L.projection v).supp,0,0,0⟩

theorem frame_ok (v : Int) : (L.frame v).Box L.sizes := by
  have a : Digit L.sizes.rest (v%L.sizes.N/L.sizes.G) :=
    quotient L.sizes.gp (modDigit L.sizes.np _)
  exact ⟨modDigit L.sizes.gp _,modDigit L.sizes.ap _,quotient L.sizes.ap a,
    ⟨Int.le_refl _,L.sizes.hp⟩,⟨Int.le_refl _,L.sizes.pp⟩,⟨Int.le_refl _,by change (0:Int)<100; decide⟩⟩

theorem identity (v : Int) : (L.frame v).base L.sizes=v%L.sizes.N := by
  have e : (L.frame v).rest L.sizes=v%L.sizes.N/L.sizes.G := Int.emod_add_mul_ediv ..
  rw [Form.base,e]
  change v%L.sizes.G+_=_
  rw [←Int.emod_emod_of_dvd v L.sizes.sub,Int.emod_add_mul_ediv]

def aux (v : Int) := L.signals.dec (L.projection v).supp

theorem aux_ok (v : Int) : L.signals.ok (L.aux v) := L.signals.reading _
theorem aux_ID (v : Int) : L.signals.enc (L.aux v)=(L.frame v).supp :=
  L.signals.calculate (L.frame_ok v).supp

theorem into {f : Form} (u : L.V) (ok : f.Range L.sizes)
    (lo : L.signals.range u) (eq : L.signals.enc u=f.supp)
    (near : Close L.sizes.N 5 (f.base L.sizes+v) w) :
    L.signals.close 10 u (L.aux v) (L.aux w) := by
  have m : Close L.sizes.N 10
      (f.base L.sizes+(L.frame v).base L.sizes) w := by
    rw [L.identity]
    obtain ⟨a,k,l,h⟩ := near
    exact ⟨a,by omega,by omega,(Mix.Residues.congr_add (Mix.Residues.congr_add rfl (Int.emod_emod ..)) rfl).trans h⟩
  have n := (Sizes.near_project ok (L.frame_ok v).range m).2.2
  apply L.signals.nearby (by decide) lo (fun i => sign (L.aux_ok v i))
  rw [eq,L.aux_ID]
  exact n

end Layout
end
end GSH.Ledger

