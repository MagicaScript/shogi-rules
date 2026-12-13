#Requires -Version 5.1
$ErrorActionPreference = 'Stop'
Push-Location -LiteralPath $PSScriptRoot
try {
    $toolchain = (Get-Content -LiteralPath 'lean-toolchain' -Raw).Trim()
    $version = $toolchain.Split(':')[-1].TrimStart('v')
    if (Get-Command elan -ErrorAction SilentlyContinue) {
        & elan toolchain install $toolchain
        if ($LASTEXITCODE -ne 0) { throw 'The pinned Lean toolchain could not be installed.' }
    }
    $installed = & lean --version
    if ($LASTEXITCODE -ne 0 -or !$installed.Contains("version $version,")) {
        throw "Install $toolchain or run with elan on PATH."
    }
    & lake build
    if ($LASTEXITCODE -ne 0) { throw 'The Lean library did not build.' }
    & lake env lean Tests.lean
    if ($LASTEXITCODE -ne 0) { throw 'The shogi regression tests failed.' }
    & lake env lean --run CaptureFreeSearch.lean
    if ($LASTEXITCODE -ne 0) { throw 'The capture-free setup enumeration failed.' }
    & lake env lean --run ColumnSearch.lean
    if ($LASTEXITCODE -ne 0) { throw 'The middle-rank defense calculation failed.' }
    & lake env lean --run ProfileAudit.lean
    if ($LASTEXITCODE -ne 0) { throw 'The blocked layouts or interior mating patterns failed.' }
    & lake env lean --run CornerMates.lean
    if ($LASTEXITCODE -ne 0) { throw 'The five-piece corner mating patterns failed.' }
    & lake env lean --run CheckingWords.lean
    if ($LASTEXITCODE -ne 0) { throw 'The checking triples failed.' }
    & lake env lean --run FourthAttack.lean
    if ($LASTEXITCODE -ne 0) { throw 'The fourth-attack verification failed.' }
}
finally {
    Pop-Location
}
