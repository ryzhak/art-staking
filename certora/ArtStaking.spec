//===========
// Helpers
//===========

// environment
definition nonzero(address account) returns bool = account != 0;
definition nonpayable(env e) returns bool = e.msg.value == 0;
definition nonzerosender(env e) returns bool = nonzero(e.msg.sender);
definition sanity(env e) returns bool = clock(e) > 0 && clock(e) <= max_uint48;

// math
definition min(mathint a, mathint b) returns mathint = a < b ? a : b;
definition max(mathint a, mathint b) returns mathint = a > b ? a : b;

// time
definition clock(env e) returns mathint = to_mathint(e.block.timestamp);
definition isSetAndPast(env e, uint48 timepoint) returns bool = timepoint != 0 && to_mathint(timepoint) <= clock(e);

//========
// Core
//========

methods {
    // Ownable
    function owner() external returns (address) envfree;
    function transferOwnership(address) external;
    function renounceOwnership() external;
    // Pausable
    function paused() external returns (bool) envfree;
    function pause() external;
    function unpause() external;
    function onlyWhenPaused() external;
    function onlyWhenNotPaused() external;
}

/*
┌─────────────────────────────────────────────────────────────────────────────────────────────────────────────────────┐
│ Function correctness: transferOwnership changes ownership                                                           │
└─────────────────────────────────────────────────────────────────────────────────────────────────────────────────────┘
*/
rule transferOwnership(env e) {
    require nonpayable(e);

    address newOwner;
    address current = owner();

    transferOwnership@withrevert(e, newOwner);
    bool success = !lastReverted;

    assert success <=> (e.msg.sender == current && newOwner != 0), "unauthorized caller or invalid arg";
    assert success => owner() == newOwner, "current owner changed";
}

/*
┌─────────────────────────────────────────────────────────────────────────────────────────────────────────────────────┐
│ Function correctness: renounceOwnership removes the owner                                                           │
└─────────────────────────────────────────────────────────────────────────────────────────────────────────────────────┘
*/
rule renounceOwnership(env e) {
    require nonpayable(e);

    address current = owner();

    renounceOwnership@withrevert(e);
    bool success = !lastReverted;

    assert success <=> e.msg.sender == current, "unauthorized caller";
    assert success => owner() == 0, "owner not cleared";
}

/*
┌─────────────────────────────────────────────────────────────────────────────────────────────────────────────────────┐
│ Rule: ownership can only change in specific ways                                                                    │
└─────────────────────────────────────────────────────────────────────────────────────────────────────────────────────┘
*/
rule onlyOwnerOrPendingOwnerCanChangeOwnership(env e, method f) filtered { 
    f -> f.selector != sig:initialize(address,uint256,uint256,uint256).selector 
}  {
    address oldCurrent = owner();

    calldataarg args;
    f(e, args);

    address newCurrent = owner();

    // If owner changes, must be either transferOwnership or renounceOwnership
    assert oldCurrent != newCurrent => (
        (e.msg.sender == oldCurrent && newCurrent != 0 && f.selector == sig:transferOwnership(address).selector) ||
        (e.msg.sender == oldCurrent && newCurrent == 0 && f.selector == sig:renounceOwnership().selector)
    );
}

/*
┌─────────────────────────────────────────────────────────────────────────────────────────────────────────────────────┐
│ Function correctness: _pause pauses the contract                                                                    │
└─────────────────────────────────────────────────────────────────────────────────────────────────────────────────────┘
*/
rule pause(env e) {
    require nonpayable(e);

    bool pausedBefore = paused();

    pause@withrevert(e);
    bool success = !lastReverted;

    bool pausedAfter = paused();

    // effect
    assert success => pausedAfter, "contract must be paused after a successful call";
}

/*
┌─────────────────────────────────────────────────────────────────────────────────────────────────────────────────────┐
│ Function correctness: _unpause unpauses the contract                                                                │
└─────────────────────────────────────────────────────────────────────────────────────────────────────────────────────┘
*/
rule unpause(env e) {
    require nonpayable(e);

    bool pausedBefore = paused();

    unpause@withrevert(e);
    bool success = !lastReverted;

    bool pausedAfter = paused();

    // effect
    assert success => !pausedAfter, "contract must be unpaused after a successful call";
}

/*
┌─────────────────────────────────────────────────────────────────────────────────────────────────────────────────────┐
│ Rules: only _pause and _unpause can change paused status                                                            │
└─────────────────────────────────────────────────────────────────────────────────────────────────────────────────────┘
*/
rule noPauseChange(env e, method f) filtered { f -> f.selector != sig:initialize(address,uint256,uint256,uint256).selector } 
{
    calldataarg args;

    bool pausedBefore = paused();
    f(e, args);
    bool pausedAfter = paused();

    assert pausedBefore != pausedAfter => (
        (!pausedAfter && f.selector == sig:unpause().selector) ||
        (pausedAfter && f.selector == sig:pause().selector)
    ), "contract's paused status can only be changed by _pause() or _unpause()";
}

//================
// Reachability
//================

// Checks that all methods have a none reverting path
rule reachability(method f) {
	env e;
	calldataarg args;
	f(e,args);
	satisfy true;
}

//=====================
// Reentrancy safety
//=====================

/**
 * This rule is for systems that don't have reentrancy guard but want to check that all external calls are either first or last operation of a transaction.
 * We verify this by hooking on calls and store operations, and checking for a call within two store operations. 
 **/


persistent ghost bool called_extcall;
persistent ghost bool storage_access_before_call;
persistent ghost bool storage_access_after_call;

// We are hooking here on "CALL" opcodes in order to capture if there was a storage access before or/and after a call
hook CALL(uint g, address addr, uint value, uint argsOffset, uint argsLength, uint retOffset, uint retLength) uint rc {
    called_extcall = true;
}

// For every store set storage_access_before_call or storage_access_after_call according to the call state
hook ALL_SSTORE(uint loc, uint v) {
    if (!called_extcall) {
       storage_access_before_call = true;
    } else {
        storage_access_after_call = true; 
    }
} 

// For every load set storage_access_before_call or storage_access_after_call according to the call state
hook ALL_SLOAD(uint loc) uint v {
    if (!called_extcall) {
       storage_access_before_call = true;
    } else {
        storage_access_after_call = true; 
    }
} 

// Check that after calling a function we are either before or after the `call`
rule reentrancySafety(method f) {
    // start with all flags false 
    require !called_extcall && !storage_access_before_call && 
            !storage_access_after_call;

    calldataarg args;
    env e;
    f(e,args);
    assert !(storage_access_before_call && storage_access_after_call), "Reentrancy weakness exists";
}

//========================
// Reentrancy view only
//========================

use builtin rule viewReentrancy;
