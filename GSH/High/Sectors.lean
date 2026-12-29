module

public import GSH.High.Layout

@[expose] public section

set_option autoImplicit false
namespace GSH.High
variable {n k : Nat} {τ : Int}

def backshift (j : Family n) (i : Nat) (l : Int) :=
  if i<j.h.val ∧ j.late=true then 0 else l

structure Sectors (F : Frame n τ k) where
  sector : Int → Family n → Family n → Int → Int → Int → Bool × Bool
  common : ∀ {t src tgt a l a' l' e}, F.band src a → F.band tgt l →
    F.band src a' → F.band tgt l' →
    sector t src tgt a l e=sector t src tgt a' l' e →
    ∀ i : Nat, src.h.val≤i → i<n →
    (t-l+a+e)%(F.lev (i+1)).L-a+backshift tgt i l =
      (t-l'+a'+e)%(F.lev (i+1)).L-a'+backshift tgt i l'

end GSH.High
