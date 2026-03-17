import Mathlib

namespace DnaComputation

inductive Base
| A | T | C | G
deriving DecidableEq, Repr

abbrev Strand := List Base
def complement : Base → Base
| Base.A => Base.T
| Base.T => Base.A
| Base.C => Base.G
| Base.G => Base.C

def complementary (s₁ s₂ : Strand) : Prop :=
  s₂ = s₁.reverse.map complement

end DnaComputation
