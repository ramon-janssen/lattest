# Check:
- changelog
- cabal update && cabal outdated
- increment version number in package.yaml and in examples/*/stack.yaml
- CI passes (or both tests and examples run locally)
- check stackage.org: Is there an LTS for a new minor or major version of GHC?
    update stack-<version>.yaml and .github/workflows/haskell.yml and test

# HACKAGE:
- Make an updated lattest-lib.cabal (e.g. by invoking stack)
- cabal sdist
- upload a package candidate: https://hackage.haskell.org/packages/candidates/upload
- cabal v2-haddock --builddir="$dir" --haddock-for-hackage --enable-doc
- upload the generated docs to the package candidate (under 'maintainer's corner')
- if all looks good, click 'publish'

# STACKAGE:
- no actions needed
