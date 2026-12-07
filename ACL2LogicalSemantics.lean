/-
Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
License: 3-clause BSD (https://spdx.org/licenses/BSD-3-Clause.html)
Author: Alessandro Coglio (www.alessandrocoglio.info)
-/

--------------------------------------------------------------------------------

import ACL2LogicalSemantics.ForMathlib
import ACL2LogicalSemantics.Logic

--------------------------------------------------------------------------------

/-!
# A Logical Semantics of ACL2

This is work in progress towards
a formalization of a logical semantics of the ACL2 language.
We will start by defining the ACL2 logic,
then work our way up eventually to the concrete syntax.

This formalization is based on:

- The paper
  [A Precise Description of the ACL2 Logic][pdl-url]
  by Matt Kaufmann and J Strother Moore,
  which we reference as '[PDL]' in the documentation,
  possibly extended with sub-designations, e.g.
  '[PDL:3.4]' for Section 3.4, and
  '[PDL:T2]' for Table 2.

- The paper
  [Structured Theory Development for a Mechanized Logic][std-url]
  by Matt Kaufmann and J Strother Moore,
  which we reference as '[STD]' in the documentation.

- The [ACL2+Books manual](http://acl2.org/doc),
  which we reference as '[man]' in the documentation,
  possibly extended with topic names, e.g. '[man:cons]'.

- The [ACL2 implementation](https://github.com/acl2/acl2),
  which we reference as '[impl]' in the documentation.

[pdl-url]: https://www.cs.utexas.edu/~moore/publications/km97a.pdf
[std-url]: https://www.cs.utexas.edu/~moore/publications/encap-story.pdf
-/
