import Lake
open Lake DSL

package extremalPolynomialGeometry where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib ExtremalPolynomialGeometry where
  srcDir := "."
