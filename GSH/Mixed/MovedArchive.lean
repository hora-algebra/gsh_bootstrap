module

public import GSH.Mixed.Shelves

@[expose] public section

/-!
Reading the new history at a later launch. The configured
effective owner is already tested by the old archive whenever
it would be an ordinary earlier comparison. No compulsory sign
is lost if its current action does not survive.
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
variable {B : History p}

def pass (U : Beacon.Tables p) (k : Nat) (B : History p) (t : Nat) (m : Message p) :=
  ∀ e r, B e r → e+t≤capacity p →
    ((slotRole r.kind ↔ m.isSlot) ∨ k<e+t) → ¬Beacon.Signed U r m.column

theorem Copied.test (a : Copied h x y B n h') :
    archival U k h' y t m ↔ archival U k h x (n+t) m ∧ pass U k B t m := by
  constructor
  · intro ok
    constructor
    · intro e f key le need
      have card : e+n≤capacity p := by omega
      have test := a.all card (f:=moved x y f)
      have no := ok (e+n) _ (test.mpr (.inl ⟨e,f,key,rfl,rfl⟩))
        (by omega) (by rw [Nat.add_assoc];exact need)
      exact mt (previous _).mpr no
    intro e r key le need
    have test := a.all (show e≤capacity p by omega) (f:=localField y r)
    have no := ok e _ (test.mpr (.inr ⟨r,key,rfl⟩)) le (.inr need)
    exact mt (fresh r _).mpr no
  rintro ⟨ok,more⟩ e f key le need
  rcases (a.all (show e≤capacity p by omega)).mp key with
    ⟨j,g,k,rfl,rfl⟩|⟨r,k,rfl⟩

  · rw [Nat.add_assoc] at need le
    exact mt (previous _).mp (ok _ _ k le need)
  rcases need with u|u
  · change false=true at u; contradiction
  exact mt (fresh _ _).mp (more _ _ k le u)

theorem archive_old {M V : Type} {u : Start p M V}
    (ok : archival U k u.past x n m)
    (life : n≤(Message.old (u.held x)).life)
    (exists₀ : (Message.old (u.held x)).present) :
    ¬Beacon.Signed U (Message.old (u.held x)).row m.column := by
  unfold Start.held at *
  cases e : u.owner with
  | none => rw [e] at exists₀; exact False.elim exists₀
  | some z =>
    rw [e] at life exists₀
    cases a : designated u.past with
    | none => rw [a] at exists₀;exact False.elim exists₀
    | some v =>
      obtain ⟨r,t⟩ := v
      rw [a] at life
      change n≤t at life
      obtain ⟨i,f,u₁,rfl,h,w⟩ := designated_active a
      have no := ok i f u₁ (by omega) (.inl h)
      let T := U.channel.table
      have b := T.moved f.row.reveal (T.offer x m.column) (-x)
      rw [T.offer_twice,show x+(-x)=0 by omega] at b
      have c := T.moved (T.store (-x) f.row.reveal) m.column 0
      rw [T.store_twice,Int.add_zero] at c
      change ¬T.signed (f.row.shift (-x)).reveal m.column
      rw [Row.shifted U.channel]
      exact mt c.mpr (mt b.mp no)

end Archive
end
end GSH.Mixed.Cold
