import Lake

open Lake DSL

package jsonschema

@[default_target] lean_lib Jsonschema

require std from git
  "https://github.com/leanprover/std4.git"@"main"
